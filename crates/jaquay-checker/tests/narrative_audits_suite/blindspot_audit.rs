//! Independent Phase-2 severe verification oracle suite for Issue #16
//! (`jaquay blindspots` / `jaquay stats --coverage`, Hard-Core Invariants B1–B6).

use jaquay_checker::{
    BlindspotConfig, PolicyKind, StatsConfig, analyze_program_stats, audit_blindspots,
};
use jaquay_ir::{CompiledProgram, IrExpr, IrProperty, compile_program};
use jaquay_lang::{parse_program, parse_program_file};
use std::path::Path;

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).unwrap_or_else(|e| panic!("parse failed: {e}\nSRC:\n{src}"));
    compile_program(&ast).unwrap_or_else(|e| panic!("compile failed: {e}\nSRC:\n{src}"))
}

fn compile_scope_expr(src: &str, expr_src: &str) -> (CompiledProgram, IrExpr) {
    let full = format!("{src}\ninvariant __scope_expr: {expr_src};");
    let prog = compile_src(&full);
    let expr = match prog.properties.last() {
        Some(IrProperty::Invariant { expr, .. }) => expr.clone(),
        _ => panic!("expected synthetic invariant expr"),
    };
    (prog, expr)
}

/// Oracle 1 — Differential Exact Mass Conservation (Forward Absorption vs. Backward SIVI)
/// across regular dialogue `<<match>>`, `ambient` `<<match>>`, and action `match` tables
/// with specialized, partial-wildcard `(Guild, _)`, and `<<default>>` / `_ =>` arms.
#[test]
fn oracle_1_differential_mass_conservation_and_wildcard_pressure() {
    let src = r#"
region Plaza, Hall;
enum Faction { None, Guild, Crown }
enum Tone { Calm, Stern }

state {
    loc: region = Plaza;
    faction: Faction = None;
    tone: Tone = Calm;
    step: int[0..2] = 0;
    resolved: bool = false;
}

navmap {
    edge Plaza -> Hall when step == 2;
}

action PickFaction() {
    requires loc == Plaza && step == 0;
    modifies faction, step;
    nondet {
        guild weight 3 => { faction = Guild; step = 1; }
        crown weight 1 => { faction = Crown; step = 1; }
    }
}

action PickTone() {
    requires loc == Plaza && step == 1;
    modifies tone, step;
    nondet {
        calm weight 1 => { tone = Calm; step = 2; }
        stern weight 1 => { tone = Stern; step = 2; }
    }
}

action JudgeAction() {
    requires loc == Hall && !resolved;
    modifies resolved;
    match (faction, tone) {
        (Guild, Calm) => { resolved = true; }
        _ => { resolved = true; }
    }
}

title: HallHerald
location: Hall
requires: !resolved
modifies: resolved
---
<<match (faction, tone)>>
    <<case (Guild, Calm)>>
        Herald: "The calm guild delegate enters."
    <<case (Guild, _)>>
        Herald: "A guild delegate of unspecified bearing enters."
    <<default>>
        Herald: "A generic courtier enters."
<<endmatch>>
<<set resolved = true>>
===

title: PlazaWatcher
ambient: true
location: Hall
requires: !resolved
---
<<match (faction, tone)>>
    <<case (Guild, Calm)>>
        Watcher: "Calm guild envoy spotted."
    <<default>>
        Watcher: "Someone else spotted."
<<endmatch>>
===
"#;
    let prog = compile_src(src);
    let bcfg = BlindspotConfig {
        policy: PolicyKind::Uniform,
        top_k: 10,
        ..BlindspotConfig::default()
    };
    let blind = audit_blindspots(&prog, bcfg, None, None).expect("blindspot audit succeeds");
    assert!(!blind.truncated);
    assert_eq!(blind.wildcard_tables.len(), 3);

    // Independent differential oracle: backward Sound Interval Value Iteration via `analyze_program_stats`.
    let scfg = StatsConfig {
        policy: PolicyKind::Uniform,
        ..StatsConfig::default()
    };
    let stats = analyze_program_stats(&prog, scfg, None, None, &[]).expect("stats succeeds");

    for wt in &blind.wildcard_tables {
        // Invariant B2: exact conservation `specialized + partial + default == total_hit_mass`.
        let sum_lo = wt.specialized_mass.lo
            + wt.partial_wildcard_mass.lo
            + wt.default_absorbed_mass.lo;
        assert!(
            (sum_lo - wt.total_hit_mass.lo).abs() <= 1e-7,
            "conservation violation on {}: sum_lo={sum_lo} vs hit_lo={}",
            wt.table_name,
            wt.total_hit_mass.lo
        );
        assert!(
            ((wt.partial_wildcard_mass.lo + wt.default_absorbed_mass.lo)
                - wt.wildcard_absorbed_mass.lo)
                .abs()
                <= 1e-9
        );
        assert_eq!(
            wt.total_reachable_tuples,
            wt.specialized_tuple_count
                + wt.partial_wildcard_tuple_count
                + wt.default_absorbed_count
        );
        assert_eq!(
            wt.wildcard_absorbed_count,
            wt.partial_wildcard_tuple_count + wt.default_absorbed_count
        );

        // Every reported absorbed tuple must carry a kernel-replayed minimal witness trace (B4).
        for ab in &wt.top_absorbed {
            assert!(
                ab.trace_replayed,
                "witness trace failed replay for {} tuple {:?}",
                wt.table_name, ab.tuple
            );
            assert!(!ab.witness_trace.is_empty());
        }
        // Deterministic descending mass ordering.
        for pair in wt.top_absorbed.windows(2) {
            assert!(pair[0].policy_mass.mid() >= pair[1].policy_mass.mid() - 1e-12);
        }
    }

    // Check HallHerald specifically:
    // Reachable tuples at Hall (!resolved): (Guild, Calm)=3/8, (Guild, Stern)=3/8, (Crown, Calm)=1/8, (Crown, Stern)=1/8.
    // At Hall (!resolved), Uniform policy splits 50/50 between `JudgeAction` and `HallHerald`.
    // So HallHerald hit mass = 0.5:
    //   specialized (Guild, Calm) = 0.5 * 3/8 = 3/16 = 0.1875
    //   partial wildcard (Guild, _) captures (Guild, Stern) = 0.5 * 3/8 = 0.1875
    //   default captures (Crown, Calm) + (Crown, Stern) = 0.5 * 2/8 = 0.125
    let herald = blind
        .wildcard_tables
        .iter()
        .find(|t| t.node_title.as_deref() == Some("HallHerald"))
        .expect("HallHerald table present");
    assert_eq!(herald.total_reachable_tuples, 4);
    assert_eq!(herald.specialized_tuple_count, 1);
    assert_eq!(herald.partial_wildcard_tuple_count, 1);
    assert_eq!(herald.default_absorbed_count, 2);
    assert!((herald.total_hit_mass.mid() - 0.5).abs() <= 1e-6);
    assert!((herald.specialized_mass.mid() - 0.1875).abs() <= 1e-6);
    assert!((herald.partial_wildcard_mass.mid() - 0.1875).abs() <= 1e-6);
    assert!((herald.default_absorbed_mass.mid() - 0.125).abs() <= 1e-6);
    assert!((herald.wildcard_pressure_ratio - 0.625).abs() <= 1e-6);

    // Cross-check HallHerald specialized + partial arm masses directly against backward SIVI in `stats.rs`.
    let sivi_guild_calm = stats
        .match_arm_masses
        .iter()
        .find(|m| m.table_name == herald.table_name && m.pattern_label == "(Guild, Calm)")
        .expect("SIVI arm present");
    assert!(
        (herald.specialized_mass.mid() - sivi_guild_calm.policy_hit_prob.mid()).abs() <= 1e-5,
        "forward={} vs backward SIVI={}",
        herald.specialized_mass.mid(),
        sivi_guild_calm.policy_hit_prob.mid()
    );
    let sivi_guild_any = stats
        .match_arm_masses
        .iter()
        .find(|m| m.table_name == herald.table_name && m.pattern_label == "(Guild, _)")
        .expect("SIVI partial arm present");
    assert!(
        (herald.partial_wildcard_mass.mid() - sivi_guild_any.policy_hit_prob.mid()).abs() <= 1e-5,
        "forward={} vs backward SIVI={}",
        herald.partial_wildcard_mass.mid(),
        sivi_guild_any.policy_hit_prob.mid()
    );

    // Check ambient PlazaWatcher: first hit of Hall (!resolved) has total hit mass = 1.0,
    // specialized (Guild, Calm) = 3/8 = 0.375, default = 5/8 = 0.625.
    let watcher = blind
        .wildcard_tables
        .iter()
        .find(|t| t.node_title.as_deref() == Some("PlazaWatcher"))
        .expect("PlazaWatcher ambient table present");
    assert!(watcher.ambient);
    assert!((watcher.total_hit_mass.mid() - 1.0).abs() <= 1e-6);
    assert!((watcher.specialized_mass.mid() - 0.375).abs() <= 1e-6);
    assert!((watcher.default_absorbed_mass.mid() - 0.625).abs() <= 1e-6);

    let sivi_watcher = stats
        .match_arm_masses
        .iter()
        .find(|m| m.table_name == watcher.table_name && m.pattern_label == "(Guild, Calm)")
        .expect("SIVI ambient arm present");
    assert!(
        (watcher.specialized_mass.mid() - sivi_watcher.policy_hit_prob.mid()).abs() <= 1e-5
    );

    // Check action-owned JudgeAction table: hit mass = 0.5, specialized = 0.1875, default = 0.3125.
    let judge = blind
        .wildcard_tables
        .iter()
        .find(|t| t.node_title.is_none())
        .expect("JudgeAction table present");
    assert!((judge.total_hit_mass.mid() - 0.5).abs() <= 1e-6);
    assert!((judge.specialized_mass.mid() - 0.1875).abs() <= 1e-6);
    assert!((judge.default_absorbed_mass.mid() - 0.3125).abs() <= 1e-6);
}

/// Oracle 2 — Unused Active Variables Soundness (Positive + 7 Negative Mutation Probes, Invariant B1).
#[test]
fn oracle_2_unused_active_vars_positive_and_mutation_negative() {
    let base_prefix = r#"
region Hub, Vault;
state {
    loc: region = Hub;
    secret: bool = false;
    karma: int[0..2] = 0;
    done: bool = false;
}
navmap {
    edge Hub -> Vault;
}
action ToggleSecret() {
    requires loc == Hub && !secret;
    modifies secret;
    secret = true;
}
action BumpKarma() {
    requires loc == Hub && karma < 2;
    modifies karma;
    karma += 1;
}
"#;

    // Positive test: VaultTalk reads NEITHER `secret` nor `karma`.
    let base_src = format!(
        "{base_prefix}
title: VaultTalk
location: Vault
requires: !done
modifies: done
---
Guard: \"Nothing to report.\"
<<set done = true>>
===
"
    );
    let base_report =
        audit_blindspots(&compile_src(&base_src), BlindspotConfig::default(), None, None)
            .expect("base audit");
    let vault_reg = base_report
        .region_blindspots
        .iter()
        .find(|r| r.region == "Vault")
        .expect("Vault region");
    let unused_reg_names: Vec<&str> = vault_reg
        .unused_active_vars
        .iter()
        .map(|u| u.var_name.as_str())
        .collect();
    assert!(unused_reg_names.contains(&"secret"), "got {unused_reg_names:?}");
    assert!(unused_reg_names.contains(&"karma"), "got {unused_reg_names:?}");

    let talk_node = base_report
        .node_blindspots
        .iter()
        .find(|n| n.node == "VaultTalk")
        .expect("VaultTalk node");
    assert!(talk_node.unobserved_entropy_bits > 0.5);
    assert!(
        talk_node
            .unused_active_vars
            .iter()
            .any(|u| u.var_name == "secret")
    );
    assert!(
        talk_node
            .unused_active_vars
            .iter()
            .any(|u| u.var_name == "karma")
    );

    // 6 mutations where `secret` IS read at Vault (must clear `secret` while keeping `karma` unused):
    let secret_mutations: Vec<(&str, &str, bool)> = vec![
        (
            "requires clause",
            r#"
title: VaultTalk
location: Vault
requires: !done && (secret || !secret)
modifies: done
---
Guard: "Guarded."
<<set done = true>>
===
"#,
            true,
        ),
        (
            "<<if>> branch",
            r#"
title: VaultTalk
location: Vault
requires: !done
modifies: done
---
<<if secret>>
    Guard: "I know the secret."
<<endif>>
<<set done = true>>
===
"#,
            true,
        ),
        (
            "<<match>> scrutinee",
            r#"
title: VaultTalk
location: Vault
requires: !done
modifies: done
---
<<match (secret)>>
    <<case true>>
        Guard: "Secret true."
    <<case false>>
        Guard: "Secret false."
<<endmatch>>
<<set done = true>>
===
"#,
            true,
        ),
        (
            "{secret} interpolation",
            r#"
title: VaultTalk
location: Vault
requires: !done
modifies: done
---
Guard: "Your secret flag is {secret}."
<<set done = true>>
===
"#,
            true,
        ),
        (
            "ambient bystander at Vault",
            r#"
title: VaultTalk
location: Vault
requires: !done
modifies: done
---
Guard: "Plain guard."
<<set done = true>>
===
title: VaultWhisper
ambient: true
location: Vault
---
<<if secret>>
    Whisper: "Psst."
<<endif>>
===
"#,
            false, // Clears Vault REGION unused flag (VaultTalk itself still ignores secret).
        ),
        (
            "transitive <<jump>> target",
            r#"
title: VaultTalk
location: Vault
requires: !done
modifies: done
---
<<set done = true>>
<<jump VaultFollowup>>
===
title: VaultFollowup
---
<<if secret>>
    Followup: "Secret seen via jump."
<<endif>>
===
"#,
            true,
        ),
    ];

    for (label, tail, clears_node_too) in secret_mutations {
        let src = format!("{base_prefix}\n{tail}");
        let rep = audit_blindspots(&compile_src(&src), BlindspotConfig::default(), None, None)
            .unwrap_or_else(|e| panic!("mutation '{label}' failed: {e}"));
        let vr = rep
            .region_blindspots
            .iter()
            .find(|r| r.region == "Vault")
            .unwrap();
        assert!(
            !vr.unused_active_vars.iter().any(|u| u.var_name == "secret"),
            "mutation '{label}' failed to clear `secret` from Vault region: {:?}",
            vr.unused_active_vars
        );
        assert!(
            vr.unused_active_vars.iter().any(|u| u.var_name == "karma"),
            "mutation '{label}' unexpectedly cleared `karma` from Vault region"
        );
        if clears_node_too {
            let vn = rep
                .node_blindspots
                .iter()
                .find(|n| n.node == "VaultTalk")
                .unwrap();
            assert!(
                !vn.unused_active_vars.iter().any(|u| u.var_name == "secret"),
                "mutation '{label}' failed to clear `secret` from VaultTalk node"
            );
        }
    }

    // 7th mutation: compound LHS assignment `karma += 0` reads `karma` before updating.
    let assign_op_src = format!(
        "{base_prefix}
title: VaultTalk
location: Vault
requires: !done
modifies: done, karma
---
<<set karma += 0>>
<<set done = true>>
===
"
    );
    let rep7 = audit_blindspots(
        &compile_src(&assign_op_src),
        BlindspotConfig::default(),
        None,
        None,
    )
    .expect("assign_op audit");
    let vn7 = rep7
        .node_blindspots
        .iter()
        .find(|n| n.node == "VaultTalk")
        .unwrap();
    assert!(!vn7.unused_active_vars.iter().any(|u| u.var_name == "karma"));
    assert!(vn7.unused_active_vars.iter().any(|u| u.var_name == "secret"));
}

/// Oracle 3 — Exact Shannon Entropy Identity (`H(S | A) = H(S) - H(A)`) & Parse-Valid Skeletons
/// (Invariants B3 & B4).
#[test]
fn oracle_3_exact_shannon_entropy_and_parseable_skeletons() {
    // 3a. Exhaustive real showcase `glass_parliament.jaq`: 0 wildcard absorption & 0.0 wasted entropy!
    let gp_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/showcase/glass_parliament.jaq");
    let gp_ast = parse_program_file(&gp_path).expect("parse glass_parliament.jaq");
    let gp_prog = compile_program(&gp_ast).expect("compile glass_parliament.jaq");
    let gp_report = audit_blindspots(&gp_prog, BlindspotConfig::default(), None, None)
        .expect("blindspots on glass_parliament");
    assert!(!gp_report.truncated);
    assert!(gp_report.wildcard_tables.len() >= 2);
    for wt in &gp_report.wildcard_tables {
        assert_eq!(wt.wildcard_absorbed_count, 0, "table {}", wt.table_name);
        assert_eq!(wt.default_absorbed_count, 0, "table {}", wt.table_name);
        assert_eq!(wt.wildcard_pressure_ratio, 0.0, "table {}", wt.table_name);
        assert!(
            wt.wasted_entropy_bits <= 1e-12,
            "exhaustive table {} should have 0 wasted entropy, got {}",
            wt.table_name,
            wt.wasted_entropy_bits
        );
    }

    // 3b. Analytical Shannon entropy check with non-uniform weights 1:2:3:4 (total = 10).
    // Specialized: (A, 0) [p = 0.1]; Default absorbs: (A, 1) [0.2], (B, 0) [0.3], (B, 1) [0.4].
    // Exact H(S) = -(0.1 log2 0.1 + 0.2 log2 0.2 + 0.3 log2 0.3 + 0.4 log2 0.4)
    // Exact H(A) = -(0.1 log2 0.1 + 0.9 log2 0.9)
    // Exact H(S|A) = H(S) - H(A).
    let weighted_src = r#"
region Start, End;
enum Side { A, B }
state {
    loc: region = Start;
    side: Side = A;
    rank: int[0..1] = 0;
    picked: bool = false;
    done: bool = false;
}
navmap {
    edge Start -> End when picked;
}
action Draw() {
    requires loc == Start && !picked;
    modifies side, rank, picked;
    nondet {
        w1 weight 1 => { side = A; rank = 0; picked = true; }
        w2 weight 2 => { side = A; rank = 1; picked = true; }
        w3 weight 3 => { side = B; rank = 0; picked = true; }
        w4 weight 4 => { side = B; rank = 1; picked = true; }
    }
}
title: Ending
location: End
requires: !done
modifies: done
---
<<match (side, rank)>>
    <<case (A, 0)>>
        Narrator: "Rare A0."
    <<default>>
        Narrator: "Generic fallback."
<<endmatch>>
<<set done = true>>
===
"#;
    let wprog = compile_src(weighted_src);
    let wrep = audit_blindspots(&wprog, BlindspotConfig::default(), None, None).expect("audit");
    let wt = &wrep.wildcard_tables[0];

    let exact_hs = -[0.1f64, 0.2, 0.3, 0.4]
        .iter()
        .map(|&p| p * p.log2())
        .sum::<f64>();
    let exact_ha = -[0.1f64, 0.9]
        .iter()
        .map(|&p| p * p.log2())
        .sum::<f64>();
    let exact_wasted = exact_hs - exact_ha;

    assert!(
        (wt.state_entropy_bits - exact_hs).abs() <= 1e-6,
        "H(S)={} vs analytical {}",
        wt.state_entropy_bits,
        exact_hs
    );
    assert!(
        (wt.arm_entropy_bits - exact_ha).abs() <= 1e-6,
        "H(A)={} vs analytical {}",
        wt.arm_entropy_bits,
        exact_ha
    );
    assert!(
        (wt.wasted_entropy_bits - exact_wasted).abs() <= 1e-6,
        "H(S|A)={} vs analytical {}",
        wt.wasted_entropy_bits,
        exact_wasted
    );
    assert!(wt.wasted_entropy_bits >= 0.0 && wt.wasted_entropy_bits <= (4.0f64).log2() + 1e-9);

    // Highest-mass absorbed tuple must be (B, 1) with p=0.4, followed by (B, 0) p=0.3, (A, 1) p=0.2.
    assert_eq!(wt.top_absorbed.len(), 3);
    assert_eq!(wt.top_absorbed[0].tuple, vec!["B", "1"]);
    assert_eq!(wt.top_absorbed[1].tuple, vec!["B", "0"]);
    assert_eq!(wt.top_absorbed[2].tuple, vec!["A", "1"]);

    // 3c. Splice generated dialogue `<<case ...>>` skeletons into the source and verify parse + compile!
    let spliced_dialogue = weighted_src.replace(
        "    <<default>>",
        &format!(
            "    {}\n    <<default>>",
            wt.top_absorbed[0].skeleton.replace('\n', "\n    ")
        ),
    );
    let spliced_prog = compile_src(&spliced_dialogue);
    let spliced_rep =
        audit_blindspots(&spliced_prog, BlindspotConfig::default(), None, None).expect("audit");
    // Adding the highest-mass arm (B, 1) must strictly reduce wasted entropy and absorbed count!
    assert_eq!(spliced_rep.wildcard_tables[0].default_absorbed_count, 2);
    assert!(spliced_rep.wildcard_tables[0].wasted_entropy_bits < wt.wasted_entropy_bits - 0.1);

    // Also verify action `match` skeleton round-trip parse + compile.
    let action_src = r#"
region Room;
enum Side { A, B }
state { loc: region = Room; side: Side = A; rank: int[0..1] = 0; done: bool = false; }
action Step() {
    requires !done;
    modifies done;
    match (side, rank) {
        (A, 1) => { done = true; }
        _ => { done = true; }
    }
}
"#;
    let act_rep = audit_blindspots(&compile_src(action_src), BlindspotConfig::default(), None, None)
        .expect("action audit");
    let act_skel = &act_rep.wildcard_tables[0].top_absorbed[0].skeleton;
    let spliced_action = action_src.replace("_ =>", &format!("{act_skel}\n        _ =>"));
    let _ = compile_src(&spliced_action);
}

/// Oracle 4 — Low-PMI Anti-Correlated & Rare-but-Reachable Combination Mining (Invariant B5).
#[test]
fn oracle_4_low_pmi_and_rare_but_reachable_combinations() {
    // Analytical setup:
    //   Left  -> Sun (9/10), Moon (1/10)  => P(Left, Sun)=0.45, P(Left, Moon)=0.05
    //   Right -> Sun (1/10), Moon (9/10)  => P(Right, Sun)=0.05, P(Right, Moon)=0.45
    //   Marginals: P(Left)=P(Right)=P(Sun)=P(Moon)=0.5
    //   PMI(Left, Moon) = PMI(Right, Sun) = log2(0.05 / 0.25) = log2(0.2) ≈ -2.321928 bits.
    let src = r#"
region Shrine;
enum Path { Unset, Left, Right }
enum Relic { None, Sun, Moon }
state {
    loc: region = Shrine;
    path: Path = Unset;
    relic: Relic = None;
    done: bool = false;
}
action GoLeft() {
    requires path == Unset && !done;
    modifies path, relic, done;
    path = Left;
    nondet {
        sun weight 9 => { relic = Sun; done = true; }
        moon weight 1 => { relic = Moon; done = true; }
    }
}
action GoRight() {
    requires path == Unset && !done;
    modifies path, relic, done;
    path = Right;
    nondet {
        sun weight 1 => { relic = Sun; done = true; }
        moon weight 9 => { relic = Moon; done = true; }
    }
}
"#;
    let (prog, done_expr) = compile_scope_expr(src, "done");
    let rep = audit_blindspots(
        &prog,
        BlindspotConfig::default(),
        Some(("done", &done_expr)),
        None,
    )
    .expect("pmi audit");

    assert_eq!(rep.surprising_combinations.len(), 2);
    let expected_pmi = (0.2f64).log2();
    for sc in &rep.surprising_combinations {
        let pair = (sc.val_a.as_str(), sc.val_b.as_str());
        assert!(
            pair == ("Left", "Moon") || pair == ("Right", "Sun"),
            "unexpected pair: {sc:?}"
        );
        assert!((sc.joint_policy_prob - 0.05).abs() <= 1e-6);
        assert!((sc.marginal_a_prob - 0.5).abs() <= 1e-6);
        assert!((sc.marginal_b_prob - 0.5).abs() <= 1e-6);
        let pmi = sc.pmi_bits.expect("finite PMI");
        assert!(
            (pmi - expected_pmi).abs() <= 1e-5,
            "pmi={pmi} vs expected {expected_pmi}"
        );
        // Under optimal adversary choosing GoLeft (or GoRight), P_mdp_max = 1/10 = 0.1!
        assert!((sc.mdp_max_prob.mid() - 0.1).abs() <= 1e-6);
        assert!(sc.trace_replayed, "witness trace must replay");
    }

    // Non-terminating world (`glass_parliament.jaq`) without `--when` must report explicit note,
    // never fabricate a distribution.
    let gp_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/showcase/glass_parliament.jaq");
    let gp_ast = parse_program_file(&gp_path).expect("parse");
    let gp_prog = compile_program(&gp_ast).expect("compile");
    let gp_rep = audit_blindspots(&gp_prog, BlindspotConfig::default(), None, None).expect("audit");
    assert!(gp_rep.surprising_combinations.is_empty());
    assert!(
        gp_rep
            .surprising_scope_note
            .as_deref()
            .is_some_and(|n| n.contains("--when")),
        "expected guidance note, got {:?}",
        gp_rep.surprising_scope_note
    );
}

/// Oracle 5 — Fail-Closed Truncation & Config Validation (Invariant B6).
#[test]
fn oracle_5_fail_closed_truncation_and_invalid_config() {
    let gp_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/showcase/glass_parliament.jaq");
    let gp_ast = parse_program_file(&gp_path).expect("parse");
    let gp_prog = compile_program(&gp_ast).expect("compile");

    let trunc_cfg = BlindspotConfig {
        max_states: 3,
        ..BlindspotConfig::default()
    };
    let trunc = audit_blindspots(&gp_prog, trunc_cfg, None, None).expect("truncated report ok");
    assert!(trunc.truncated);
    assert!(trunc.region_blindspots.is_empty());
    assert!(trunc.node_blindspots.is_empty());
    assert!(trunc.wildcard_tables.is_empty());
    assert!(trunc.surprising_combinations.is_empty());

    // Invalid configs fail closed with Err.
    assert!(
        audit_blindspots(
            &gp_prog,
            BlindspotConfig {
                max_states: 0,
                ..BlindspotConfig::default()
            },
            None,
            None
        )
        .is_err()
    );
    assert!(
        audit_blindspots(
            &gp_prog,
            BlindspotConfig {
                epsilon: 0.0,
                ..BlindspotConfig::default()
            },
            None,
            None
        )
        .is_err()
    );
    assert!(
        audit_blindspots(
            &gp_prog,
            BlindspotConfig {
                epsilon: f64::NAN,
                ..BlindspotConfig::default()
            },
            None,
            None
        )
        .is_err()
    );
    assert!(
        audit_blindspots(
            &gp_prog,
            BlindspotConfig {
                max_iters: 0,
                ..BlindspotConfig::default()
            },
            None,
            None
        )
        .is_err()
    );
    assert!(
        audit_blindspots(
            &gp_prog,
            BlindspotConfig::default(),
            None,
            Some(&["nonexistent_var".to_string()])
        )
        .is_err()
    );
}
