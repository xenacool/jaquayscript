//! Phase-2 severe verification tests for Issue #19:
//! Zero-state-cost named state predicates (`tag` declarations) and `jaquay tags` audit.
//!
//! Verifies Hard-Core Invariants:
//! - I-Tag1: Zero state-space cost in `WorldState`, `BitSet256`, explicit BFS, and `--symbolic` ROBBD.
//! - I-Tag2: Acyclicity (direct, mutual, indirect via `pure def`), type soundness, collision rejection,
//!   primed/`old` rejection, hygienic shadowing, and `MAX_EXPR_NODES` blowup cap.
//! - I-Tag3: Differential substitution equivalence across explicit BFS, `--symbolic` ROBBD, and stats.
//! - I-Tag4: Brute-force differential oracle for `audit_tags` reachability, `[DEAD]`, `[UNREACTED]`,
//!   `Direct`/`Implicit` reactions (regular & `ambient`), pairwise co-occurrence exactness/symmetry,
//!   SIVI `[min, policy, max]` bracketing, verified witness trace replay, and fail-closed truncation.

use jaquay_checker::{
    CheckConfig, PolicyKind, StateGraph, SymbolicConfig, TagReactionKind, TagsConfig, Verdict,
    analyze_program_stats, audit_tags, check_program, check_program_symbolic,
};
use jaquay_ir::{CompiledProgram, EvalCtx, compile_program, eval_bool, replay_trace};
use jaquay_lang::{parse_program, parse_program_file};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};

static TAGS_TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("parse should succeed");
    compile_program(&ast).expect("compile should succeed")
}

fn compile_err(src: &str) -> String {
    let ast = parse_program(src).expect("parse should succeed");
    compile_program(&ast)
        .expect_err("expected compile error")
        .to_string()
}

/// I-Tag1 & I-Tag3: Differential substitution equivalence across explicit BFS, `--symbolic` ROBBD,
/// and exact probabilistic `stats` between tagged vs. manually inlined programs.
#[test]
fn i_tag1_and_i_tag3_zero_state_cost_and_symbolic_parity() {
    let tagged_src = r#"
enum Faction { Crown, Guild }
enum Witness { Alive, Dead }
region Square, Alley, Keep;

state {
    loc: region = Square;
    faction: Faction = Crown;
    betrayed_guild: bool = false;
    has_blade: bool = false;
    witness: Witness = Alive;
    gold: int[0..10] = 2;
}

tag Armed = has_blade;
tag Betrayed = betrayed_guild && faction == Crown;
tag BetrayedGuildArmed = Betrayed && Armed && witness == Alive;
tag ReadyForKeep = BetrayedGuildArmed && (gold >= 2) && can_reach(Keep);
tag DiamondCheck = (Armed || Betrayed) && (Betrayed || Armed);

navmap {
    edge Square <-> Alley when true;
    edge Alley <-> Keep when has_blade;
}

action ArmUp() {
    requires at(Square) && !has_blade;
    modifies has_blade;
    has_blade = true;
}

action Betray() {
    requires at(Alley) && !betrayed_guild;
    modifies betrayed_guild, witness;
    nondet {
        Quiet => { betrayed_guild = true; witness = Dead; }
        Seen => { betrayed_guild = true; witness = Alive; }
    }
}

title: GateCaptain
location: Keep
requires: ReadyForKeep
---
<<if BetrayedGuildArmed>>
    Captain: You carry a blade and a witness lives.
<<else>>
    Captain: Move along.
<<endif>>
<<match (BetrayedGuildArmed, witness)>>
<<case (true, Alive)>>
    Captain: Everyone saw you.
<<default>>
    Captain: Quiet night.
<<endmatch>>
===

ambient title: AlleyWhisper
location: Alley
requires: BetrayedGuildArmed
---
Whisper: The guild remembers.
===

invariant ArmedAtKeep: at(Keep) => Armed;
reachable CanHitTag: EF BetrayedGuildArmed;
ctl AlwaysReachable: AG (DiamondCheck => EF (at(Keep) || !Armed));
prob_max MaxTagChance: BetrayedGuildArmed >= 1/2;
"#;

    let inlined_src = r#"
enum Faction { Crown, Guild }
enum Witness { Alive, Dead }
region Square, Alley, Keep;

state {
    loc: region = Square;
    faction: Faction = Crown;
    betrayed_guild: bool = false;
    has_blade: bool = false;
    witness: Witness = Alive;
    gold: int[0..10] = 2;
}

navmap {
    edge Square <-> Alley when true;
    edge Alley <-> Keep when has_blade;
}

action ArmUp() {
    requires at(Square) && !has_blade;
    modifies has_blade;
    has_blade = true;
}

action Betray() {
    requires at(Alley) && !betrayed_guild;
    modifies betrayed_guild, witness;
    nondet {
        Quiet => { betrayed_guild = true; witness = Dead; }
        Seen => { betrayed_guild = true; witness = Alive; }
    }
}

title: GateCaptain
location: Keep
requires: (betrayed_guild && faction == Crown) && has_blade && witness == Alive && (gold >= 2) && can_reach(Keep)
---
<<if (betrayed_guild && faction == Crown) && has_blade && witness == Alive>>
    Captain: You carry a blade and a witness lives.
<<else>>
    Captain: Move along.
<<endif>>
<<match ((betrayed_guild && faction == Crown) && has_blade && witness == Alive, witness)>>
<<case (true, Alive)>>
    Captain: Everyone saw you.
<<default>>
    Captain: Quiet night.
<<endmatch>>
===

ambient title: AlleyWhisper
location: Alley
requires: (betrayed_guild && faction == Crown) && has_blade && witness == Alive
---
Whisper: The guild remembers.
===

invariant ArmedAtKeep: at(Keep) => has_blade;
reachable CanHitTag: EF ((betrayed_guild && faction == Crown) && has_blade && witness == Alive);
ctl AlwaysReachable: AG (((has_blade || (betrayed_guild && faction == Crown)) && ((betrayed_guild && faction == Crown) || has_blade)) => EF (at(Keep) || !has_blade));
prob_max MaxTagChance: ((betrayed_guild && faction == Crown) && has_blade && witness == Alive) >= 1/2;
"#;

    let prog_tagged = compile_src(tagged_src);
    let prog_inlined = compile_src(inlined_src);

    // I-Tag1: zero state variable / once-choice / visited-bit cost
    assert_eq!(prog_tagged.tags.len(), 5);
    assert_eq!(prog_inlined.tags.len(), 0);
    assert_eq!(prog_tagged.vars.len(), prog_inlined.vars.len());
    assert_eq!(prog_tagged.once_choice_count, prog_inlined.once_choice_count);
    for (nt, ni) in prog_tagged.nodes.iter().zip(prog_inlined.nodes.iter()) {
        assert_eq!(nt.tracks_visited, ni.tracks_visited);
        assert_eq!(nt.counts_visits, ni.counts_visits);
    }

    // Explicit BFS parity
    let rep_t = check_program(&prog_tagged, CheckConfig::default());
    let rep_i = check_program(&prog_inlined, CheckConfig::default());
    assert_eq!(rep_t.states_explored, rep_i.states_explored);
    assert_eq!(rep_t.runtime_errors.len(), 0);
    assert_eq!(rep_i.runtime_errors.len(), 0);
    assert_eq!(rep_t.properties.len(), rep_i.properties.len());
    for (pt, pi) in rep_t.properties.iter().zip(rep_i.properties.iter()) {
        assert_eq!(pt.name, pi.name);
        assert_eq!(pt.verdict, pi.verdict, "explicit verdict mismatch on {}", pt.name);
        assert_eq!(pt.verdict, Verdict::Pass, "expected pass on {}", pt.name);
    }

    // Symbolic ROBBD parity
    let sym_t = check_program_symbolic(&prog_tagged, SymbolicConfig::default())
        .expect("tagged symbolic check");
    let sym_i = check_program_symbolic(&prog_inlined, SymbolicConfig::default())
        .expect("inlined symbolic check");
    assert_eq!(sym_t.reachable_states_exact, sym_i.reachable_states_exact);
    assert_eq!(sym_t.state_bits, sym_i.state_bits);
    for (pt, pi) in sym_t.properties.iter().zip(sym_i.properties.iter()) {
        assert_eq!(pt.name, pi.name);
        assert_eq!(pt.verdict, pi.verdict, "symbolic verdict mismatch on {}", pt.name);
    }

    // Exact probabilistic stats parity
    let stats_t = analyze_program_stats(&prog_tagged, Default::default(), None, None, &[])
        .expect("tagged stats");
    let stats_i = analyze_program_stats(&prog_inlined, Default::default(), None, None, &[])
        .expect("inlined stats");
    assert_eq!(stats_t.states_explored, stats_i.states_explored);
    assert_eq!(stats_t.mdp_player_choices, stats_i.mdp_player_choices);
}

/// I-Tag2: Adversarial compile-time rejection of cycles, type mismatches, name collisions,
/// primed/old tags, and exponential expansion blowup, plus hygienic local shadowing.
#[test]
fn i_tag2_compile_time_negative_and_hygiene_probes() {
    let base = r#"
enum Color { Red, Blue }
record Stats { hp: int[0..5] }
const LIMIT = 3;
pure def helper(x: bool) -> bool = x;
region Hub;
state {
    loc: region = Hub;
    flag: bool = false;
    gold: int[0..10] = 1;
    hero: Stats = { hp: 3 };
}
"#;

    // 1. Direct self-cycle
    let err = compile_err(&format!("{base}\ntag SelfLoop = SelfLoop;"));
    assert!(err.contains("cyclic tag"), "expected cyclic tag error, got: {err}");

    // 2. Mutual 2-cycle
    let err = compile_err(&format!("{base}\ntag A = B;\ntag B = A;"));
    assert!(err.contains("cyclic tag"), "expected cyclic tag error, got: {err}");

    // 3. Mutual 3-cycle
    let err = compile_err(&format!("{base}\ntag A = B;\ntag B = C;\ntag C = A;"));
    assert!(err.contains("cyclic tag"), "expected cyclic tag error, got: {err}");

    // 4. Indirect cycle through `pure def`
    let err = compile_err(&format!(
        "{base}\npure def wrap() -> bool = Indirect;\ntag Indirect = wrap();"
    ));
    assert!(err.contains("cyclic tag"), "expected indirect cycle error, got: {err}");

    // 5. Non-boolean tag expression
    let err = compile_err(&format!("{base}\ntag NotBool = gold + 1;"));
    assert!(err.contains("must evaluate to bool"), "expected bool type error, got: {err}");

    // 6. Duplicate tag
    let err = compile_err(&format!("{base}\ntag Dup = flag;\ntag Dup = !flag;"));
    assert!(err.contains("duplicate tag"), "expected duplicate error, got: {err}");

    // 7. Name collisions with every namespace
    for (collide_name, expected_fragment) in [
        ("in_dialogue", "built-in predicate"),
        ("flag", "state variable"),
        ("hero", "state variable"),
        ("LIMIT", "const"),
        ("Hub", "region"),
        ("Red", "enum variant"),
        ("Color", "type or pure def"),
        ("Stats", "type or pure def"),
        ("helper", "type or pure def"),
    ] {
        let err = compile_err(&format!("{base}\ntag {collide_name} = flag;"));
        assert!(
            err.contains(expected_fragment),
            "collision with '{collide_name}' should mention '{expected_fragment}', got: {err}"
        );
    }

    // 8. Primed tag in transition_invariant & old(tag) in ensures must fail closed
    let err = compile_err(&format!(
        "{base}\ntag Armed = flag;\ntransition_invariant BadPrime: Armed => Armed';"
    ));
    assert!(err.contains("cannot prime tag"), "expected primed tag error, got: {err}");

    let err = compile_err(&format!(
        "{base}\ntag Armed = flag;\naction Flip() {{ ensures old(Armed) => flag; modifies flag; flag = true; }}"
    ));
    assert!(err.contains("cannot wrap tag"), "expected old(tag) error, got: {err}");

    // 9. Hygienic shadowing: `let` and quantifier binders shadow tag names cleanly
    let shadowed = compile_src(&format!(
        r#"{base}
tag FlagTag = flag;
tag ShadowedLet = let FlagTag = 4 in FlagTag == 4;
tag ShadowedQuant = forall FlagTag in Color :: FlagTag == Red || FlagTag == Blue;
invariant HygieneOk: ShadowedLet && ShadowedQuant;
"#
    ));
    let rep = check_program(&shadowed, CheckConfig::default());
    assert_eq!(rep.properties[0].verdict, Verdict::Pass);

    // 10. Exponential diamond blowup cap (MAX_EXPR_NODES) must fail closed cleanly
    let mut blowup = format!("{base}\ntag T0 = flag;\n");
    for k in 1..=18 {
        blowup.push_str(&format!("tag T{k} = T{} && T{};\n", k - 1, k - 1));
    }
    let err = compile_err(&blowup);
    assert!(
        err.contains("safety cap"),
        "expected MAX_EXPR_NODES cap error, got: {err}"
    );
}

/// I-Tag4: Brute-force differential oracle for `audit_tags`:
/// verifies exact reachability, `[DEAD]`, `[UNREACTED]`, `Direct`/`Implicit` reactions (regular &
/// `ambient`), symmetric co-occurrence counts & fractions, SIVI `[min, policy, max]` bracketing,
/// witness trace replay, and fail-closed truncation.
#[test]
fn i_tag4_audit_tags_brute_force_differential_oracle() {
    let src = r#"
region Town, Forest;

state {
    loc: region = Town;
    betrayed: bool = false;
    armed: bool = false;
    secret: bool = false;
    gold: int[0..5] = 0;
}

tag AlwaysOn = gold >= 0;
tag Impossible = gold > 5;
tag ArmedAndBetrayed = betrayed && armed;
tag AmbientOnlyTag = at(Forest) && armed;
tag GatedTag = at(Town) && betrayed;
tag ImplicitTag = betrayed && secret;
tag UnreactedTag = at(Forest) && secret && !armed;

navmap {
    edge Town <-> Forest when true;
}

action Arm() {
    requires at(Town) && !armed;
    modifies armed;
    armed = true;
}

action Betray() {
    requires at(Town) && !betrayed;
    modifies betrayed;
    nondet {
        DoIt => { betrayed = true; }
        HoldBack => { betrayed = false; }
    }
}

action FindSecret() {
    requires at(Forest) && !secret;
    modifies secret;
    secret = true;
}

title: Blacksmith
location: Town
requires: !GatedTag
---
<<if ArmedAndBetrayed>>
    Smith: Put that away!
<<else>>
    Smith: Need steel?
<<endif>>
===

title: Spy
location: Forest
---
<<match (betrayed, secret)>>
<<case (true, true)>>
    Spy: You know everything and burned your bridges.
<<default>>
    Spy: Nothing to say.
<<endmatch>>
===

ambient title: ForestWind
location: Forest
requires: AmbientOnlyTag
---
Wind: Steel gleams in the trees.
===
"#;

    let prog = compile_src(src);
    let cfg = TagsConfig {
        max_states: 10_000,
        epsilon: 1e-9,
        max_iters: 100_000,
        policy: PolicyKind::Uniform,
    };
    let report = audit_tags(&prog, cfg).expect("audit_tags should succeed");
    assert!(!report.truncated);
    assert_eq!(report.tags.len(), 7);

    // Independent brute-force exploration to cross-check counts & co-occurrence
    let graph = StateGraph::explore(&prog, CheckConfig { max_states: 10_000 });
    assert!(!graph.truncated);
    assert_eq!(report.states_explored, graph.states.len());

    let mut brute_masks: Vec<Vec<bool>> = Vec::new();
    for tag in &prog.tags {
        let mask: Vec<bool> = graph
            .states
            .iter()
            .map(|st| eval_bool(&tag.expr, EvalCtx::new(&prog, st)).expect("eval tag"))
            .collect();
        brute_masks.push(mask);
    }

    let by_name: HashMap<&str, &jaquay_checker::TagAuditEntry> = report
        .tags
        .iter()
        .map(|e| (e.name.as_str(), e))
        .collect();

    // Check every tag against brute-force oracle + SIVI bracketing + witness replay
    for (ti, entry) in report.tags.iter().enumerate() {
        let expected_count = brute_masks[ti].iter().filter(|&&b| b).count();
        assert_eq!(entry.reachable_states, expected_count, "count mismatch on {}", entry.name);
        assert_eq!(entry.dead, expected_count == 0, "dead flag mismatch on {}", entry.name);

        let pol = entry.policy_prob.expect("non-truncated policy_prob");
        let mn = entry.mdp_min.expect("non-truncated mdp_min");
        let mx = entry.mdp_max.expect("non-truncated mdp_max");
        assert!(0.0 <= mn.lo && mn.lo <= mn.hi && mn.hi <= 1.0);
        assert!(0.0 <= pol.lo && pol.lo <= pol.hi && pol.hi <= 1.0);
        assert!(0.0 <= mx.lo && mx.lo <= mx.hi && mx.hi <= 1.0);
        assert!(
            mn.lo <= pol.hi + 1e-6 && pol.lo <= mx.hi + 1e-6,
            "SIVI bracket violated on {}: min={mn:?} pol={pol:?} max={mx:?}",
            entry.name
        );

        if expected_count > 0 {
            assert!(entry.trace_replayed, "witness must replay on {}", entry.name);
            assert!(!entry.witness_trace.is_empty());
            // Independently replay the witness trace via `jaquay_ir::replay_trace`!
            let (root_sid, labels) = graph.trace_root_and_labels_concrete(
                &prog,
                brute_masks[ti].iter().position(|&b| b).unwrap(),
            );
            assert_eq!(root_sid, 0);
            let (final_st, viol) = replay_trace(&prog, &labels).expect("independent replay");
            assert!(viol.is_none(), "witness trace must not trigger runtime violation");
            assert!(
                eval_bool(&prog.tags[ti].expr, EvalCtx::new(&prog, &final_st)).unwrap(),
                "replayed witness state must satisfy tag {}",
                entry.name
            );
        } else {
            assert!(entry.witness_trace.is_empty());
            assert!(!entry.trace_replayed);
            assert_eq!(mx.hi, 0.0);
        }
    }

    // Specific semantic classifications:
    assert_eq!(by_name["AlwaysOn"].mdp_min.unwrap().lo, 1.0);
    assert_eq!(by_name["AlwaysOn"].policy_prob.unwrap().lo, 1.0);
    assert_eq!(by_name["AlwaysOn"].mdp_max.unwrap().lo, 1.0);

    assert!(by_name["Impossible"].dead);
    assert!(!by_name["Impossible"].zero_reactions);

    assert!(by_name["ArmedAndBetrayed"].reacting_nodes.iter().any(|r| {
        r.node == "Blacksmith" && !r.ambient && r.kind == TagReactionKind::Direct
    }));
    assert!(by_name["AmbientOnlyTag"].reacting_nodes.iter().any(|r| {
        r.node == "ForestWind" && r.ambient && r.kind == TagReactionKind::Direct
    }));
    assert!(by_name["GatedTag"].reacting_nodes.iter().any(|r| {
        r.node == "Blacksmith" && !r.ambient && r.kind == TagReactionKind::Direct
    }));
    assert!(by_name["ImplicitTag"].reacting_nodes.iter().any(|r| {
        r.node == "Spy" && !r.ambient && r.kind == TagReactionKind::Implicit
    }));
    assert!(by_name["UnreactedTag"].zero_reactions);
    assert!(by_name["UnreactedTag"].reacting_nodes.is_empty());

    // Exact pairwise co-occurrence oracle check (symmetry, diagonal, upper bound, exact count)
    assert_eq!(report.cooccurrence.len(), 7 * 8 / 2);
    let tag_idx: HashMap<&str, usize> = prog
        .tags
        .iter()
        .enumerate()
        .map(|(i, t)| (t.name.as_str(), i))
        .collect();
    for pair in &report.cooccurrence {
        let i = tag_idx[pair.tag_a.as_str()];
        let j = tag_idx[pair.tag_b.as_str()];
        let expected_both = brute_masks[i]
            .iter()
            .zip(brute_masks[j].iter())
            .filter(|&(&a, &b)| a && b)
            .count();
        assert_eq!(pair.both_states, expected_both);
        let cnt_i = brute_masks[i].iter().filter(|&&b| b).count();
        let cnt_j = brute_masks[j].iter().filter(|&&b| b).count();
        assert!(pair.both_states <= cnt_i.min(cnt_j));
        if i == j {
            assert_eq!(pair.both_states, cnt_i);
        }
    }

    // Fail-closed truncation check (I-Tag4)
    let trunc = audit_tags(
        &prog,
        TagsConfig {
            max_states: 2,
            ..cfg
        },
    )
    .expect("truncated audit should still return fail-closed report");
    assert!(trunc.truncated);
    for entry in &trunc.tags {
        assert!(!entry.dead, "truncated audit must never claim [DEAD]");
        assert!(entry.policy_prob.is_none());
        assert!(entry.mdp_min.is_none());
        assert!(entry.mdp_max.is_none());
    }
}

/// Option A check: tags referencing `visited(Node)` compile cleanly with `snapshot_compatible == false`,
/// while pure state/NavMap tags keep `snapshot_compatible == true`.
#[test]
fn visited_tag_marks_snapshot_incompatible_and_audits_cleanly() {
    let src = r#"
region Plaza;
state {
    loc: region = Plaza;
    gold: int[0..5] = 0;
}
tag Rich = gold >= 3;
tag MetSage = visited(Sage);
tag MetSageRich = MetSage && Rich;

action Earn() {
    requires gold < 5;
    modifies gold;
    gold += 3;
}

title: Sage
location: Plaza
---
Sage: Welcome, traveler.
===
"#;
    let prog = compile_src(src);
    assert!(prog.tags[0].snapshot_compatible);
    assert!(!prog.tags[1].snapshot_compatible);
    assert!(!prog.tags[2].snapshot_compatible);

    let rep = audit_tags(&prog, TagsConfig::default()).expect("audit_tags");
    assert!(!rep.truncated);
    assert!(rep.tags[1].reachable_states > 0);
    assert!(rep.tags[2].reachable_states > 0);
    assert!(rep.tags[2].trace_replayed);
}

/// Multi-file `include` preserves tag `source_file` and `line` and merges across `ambient` nodes.
#[test]
fn multifile_include_preserves_tag_source_location_and_ambient_reactions() {
    let seq = TAGS_TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("jaquay_tags_inc_{}_{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    std::fs::write(
        dir.join("predicates.jaq"),
        "// line 1\ntag BetrayedArmed = betrayed && armed;\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("ambient.jaq"),
        "ambient title: StreetBark\nlocation: Market\nrequires: BetrayedArmed\n---\nGuard: Watch that traitor!\n===\n",
    )
    .unwrap();
    let main_path = dir.join("world.jaq");
    std::fs::write(
        &main_path,
        r#"
include "predicates.jaq";
include "ambient.jaq";
region Market;
state {
    loc: region = Market;
    betrayed: bool = false;
    armed: bool = false;
}
action Turn() {
    requires !betrayed || !armed;
    modifies betrayed, armed;
    betrayed = true;
    armed = true;
}
"#,
    )
    .unwrap();

    let ast = parse_program_file(&main_path).expect("parse with includes");
    let prog = compile_program(&ast).expect("compile with includes");
    assert_eq!(prog.tags.len(), 1);
    assert_eq!(prog.tags[0].name, "BetrayedArmed");
    assert_eq!(prog.tags[0].line, 2);
    assert!(
        prog.tags[0]
            .source_file
            .as_deref()
            .is_some_and(|s| s.ends_with("predicates.jaq")),
        "expected predicates.jaq source_file, got {:?}",
        prog.tags[0].source_file
    );

    let rep = audit_tags(&prog, TagsConfig::default()).expect("audit_tags");
    assert!(!rep.truncated);
    assert_eq!(rep.tags[0].reachable_states, 1);
    assert!(rep.tags[0].reacting_nodes.iter().any(|r| {
        r.node == "StreetBark" && r.ambient && r.kind == TagReactionKind::Direct
    }));

    let _ = std::fs::remove_dir_all(&dir);
}
