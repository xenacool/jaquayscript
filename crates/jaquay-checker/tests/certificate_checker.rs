//! Severe end-to-end verification and adversarial tamper falsification suite
//! for Issue #21: proof-carrying verified certificates checked by Lean 4 (`Cert.lean`
//! via `jaquay-lean-oracle`) and the checked-`i128` Rust mirror.

use jaquay_checker::{
    BlindspotConfig, Certificate, CertificateBundle, CheckOptions, ExactMdp,
    ForwardAbsorptionCert, MdpOptMode, MdpSiviCert, NoSoftlockCert, Rat, RatEdge,
    SafetyCert, SafetyRefutationCert, StatsConfig, ThresholdOp, ThresholdSpec,
    build_forward_absorption_cert, build_mdp_sivi_cert, default_lean_oracle_path,
    emit_blindspots_certificates, emit_check_certificates, emit_stats_certificates,
    verify_bundle_lean, verify_bundle_rust,
};
use jaquay_ir::compile_program;
use jaquay_lang::{parse_program, parse_program_file};
use std::path::Path;

fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
}

fn oracle_path() -> std::path::PathBuf {
    let bin = workspace_root().join("proofs/metatheory/.lake/build/bin/jaquay-lean-oracle");
    if bin.is_file() {
        return bin;
    }
    default_lean_oracle_path().expect(
        "jaquay-lean-oracle binary not found; build with `cd proofs/metatheory && lake build jaquay-lean-oracle`",
    )
}

fn assert_bundle_valid_both(bundle: &CertificateBundle, ctx: &str) {
    assert!(
        !bundle.certificates.is_empty(),
        "{ctx}: expected at least one emitted certificate"
    );
    // Verify JSON round-trip serialization/deserialization cleanly!
    let json = serde_json::to_string(bundle)
        .unwrap_or_else(|e| panic!("{ctx}: failed to serialize bundle to JSON: {e}"));
    let roundtripped: CertificateBundle = serde_json::from_str(&json)
        .unwrap_or_else(|e| panic!("{ctx}: failed to deserialize bundle from JSON: {e}"));
    let bin = oracle_path();
    let lean_rep = verify_bundle_lean(&roundtripped, Some(&bin), 20)
        .unwrap_or_else(|e| panic!("{ctx}: Lean verifier failed: {e}"));
    let rust_rep = verify_bundle_rust(&roundtripped)
        .unwrap_or_else(|e| panic!("{ctx}: Rust mirror verifier failed: {e}"));
    assert_eq!(lean_rep.total, rust_rep.total, "{ctx}: result count mismatch");
    for (l, r) in lean_rep.results.iter().zip(rust_rep.results.iter()) {
        assert!(
            l.valid,
            "{ctx}: Lean rejected certificate '{}' ({}): {:?}",
            l.label, l.cert_kind, l.detail
        );
        assert!(
            r.valid,
            "{ctx}: Rust mirror rejected certificate '{}' ({}): {:?}",
            r.label, r.cert_kind, r.detail
        );
    }
    assert!(lean_rep.all_valid && rust_rep.all_valid);
}

fn assert_cert_rejected_both(cert: Certificate, tamper_name: &str) {
    let bundle = CertificateBundle {
        schema_version: 1,
        source_command: "tamper_test".into(),
        states_explored: 0,
        assumptions: Vec::new(),
        omitted_properties: Vec::new(),
        certificates: vec![cert],
    };
    let bin = oracle_path();
    let lean_rejected = match verify_bundle_lean(&bundle, Some(&bin), 20) {
        Ok(rep) => !rep.all_valid && rep.results.len() == 1 && !rep.results[0].valid,
        Err(_) => true, // Fail-closed parse/bounds rejection is also valid rejection.
    };
    let rust_rejected = match verify_bundle_rust(&bundle) {
        Ok(rep) => !rep.all_valid && rep.results.len() == 1 && !rep.results[0].valid,
        Err(_) => true,
    };
    assert!(
        lean_rejected,
        "TAMPER ESCAPED LEAN CHECKER: '{tamper_name}' was accepted!"
    );
    assert!(
        rust_rejected,
        "TAMPER ESCAPED RUST MIRROR: '{tamper_name}' was accepted!"
    );
}

#[test]
fn cert_1_end_to_end_check_examples_and_refutation() {
    // 1. Real example `examples/benchmarks/water_jugs.jaq` (invariants + anti-softlock).
    let jugs_path = workspace_root().join("examples/benchmarks/water_jugs.jaq");
    let ast = parse_program_file(&jugs_path).expect("parse water_jugs.jaq");
    let prog = compile_program(&ast).expect("compile water_jugs.jaq");
    let bundle = emit_check_certificates(&prog, CheckOptions::default())
        .expect("emit check certs for water_jugs.jaq");
    assert_bundle_valid_both(&bundle, "water_jugs.jaq");

    // 2. Real example `examples/mini_jaquays/dungeon.jaq` (multi-branch dialogue + navmap + invariants + anti-softlock).
    let dungeon_path = workspace_root().join("examples/mini_jaquays/dungeon.jaq");
    let ast = parse_program_file(&dungeon_path).expect("parse dungeon.jaq");
    let prog = compile_program(&ast).expect("compile dungeon.jaq");
    let bundle = emit_check_certificates(&prog, CheckOptions::default())
        .expect("emit check certs for dungeon.jaq");
    assert_bundle_valid_both(&bundle, "dungeon.jaq");

    // 3. Inline program with `invariant` (PASS), `invariant` (FAIL -> SafetyRefutationCert),
    //    `no_softlock` (PASS -> NoSoftlockCert), `prob_max` (PASS), and `prob_min` (PASS).
    let src = r#"
        state {
            stage: int[0..2] = 0;
            won: bool = false;
            failed_flag: bool = false;
        }
        action RiskyGambit() {
            requires stage == 0;
            modifies stage, won;
            nondet {
                Win weight 3 => { stage = 2; won = true; }
                Lose weight 1 => { stage = 1; won = false; }
            }
        }
        action SafePath() {
            requires stage == 0;
            modifies stage, won;
            nondet {
                Win weight 1 => { stage = 2; won = true; }
                Lose weight 1 => { stage = 1; won = false; }
            }
        }
        action Recover() {
            requires stage == 1;
            modifies stage, won, failed_flag;
            stage = 2;
            won = true;
            failed_flag = true;
        }
        invariant StageBounded: stage >= 0 && stage <= 2;
        invariant NeverFailFlag: !failed_flag;
        no_softlock AlwaysWinnable: AG(EF(won));
        prob_max MaxWinHigh: won >= 3/4;
        prob_min MinWinCertain: won >= 1/1;
    "#;
    let ast = parse_program(src).expect("parse inline check program");
    let prog = compile_program(&ast).expect("compile inline check program");
    let bundle = emit_check_certificates(&prog, CheckOptions::default())
        .expect("emit check certs for inline program");
    assert!(
        bundle
            .certificates
            .iter()
            .any(|c| matches!(c, Certificate::Safety(_))),
        "expected SafetyCert"
    );
    assert!(
        bundle
            .certificates
            .iter()
            .any(|c| matches!(c, Certificate::SafetyRefutation(_))),
        "expected SafetyRefutationCert for NeverFailFlag"
    );
    assert!(
        bundle
            .certificates
            .iter()
            .any(|c| matches!(c, Certificate::NoSoftlock(_))),
        "expected NoSoftlockCert"
    );
    assert!(
        bundle
            .certificates
            .iter()
            .filter(|c| matches!(c, Certificate::MdpSivi(_)))
            .count()
            >= 2,
        "expected both prob_max and prob_min MdpSiviCerts"
    );
    assert_bundle_valid_both(&bundle, "inline_check_all_kinds");
}

#[test]
fn cert_2_end_to_end_stats_and_blindspots_with_empty_category_guard() {
    // Program with weighted branches, rational inline skill check (`prob 2/5`), cyclic retry
    // (producing occupation measure `nu > 1`), regular reaction table with ZERO default-absorbed
    // tuples (exercising the empty-category zero-inflation guard!), and ambient reaction table.
    let src = r#"
        region Hall;
        enum Faction { Guild, Crown }
        enum Mood { Calm, Tense }
        state {
            location: region = Hall;
            faction: Faction = Guild;
            mood: Mood = Calm;
            resolved: bool = false;
            tries: int[0..2] = 0;
        }
        action RetryPrep() {
            requires !resolved && tries < 2;
            modifies mood, tries;
            nondet {
                Stay weight 1 => { tries = tries + 1; }
                Tense weight 2 => { mood = Tense; tries = tries + 1; }
            }
        }
        action FlipFaction() {
            requires !resolved && faction == Guild;
            modifies faction;
            faction = Crown;
        }
        title: Herald
        location: Hall
        requires: !resolved
        modifies: resolved
        ---
        <<match (faction, mood)>>
        <<case (Guild, Calm)>>
            Herald: "Calm guild envoy."
        <<case (Crown, _)>>
            Herald: "Crown envoy."
        <<case (_, Tense)>>
            Herald: "Tense envoy."
        <<default>>
            Herald: "Fallback (unreachable when all reachable pairs match above!)."
        <<endmatch>>
        -> Persuade the court <<red_check Persuade prob 2/5>>
            <<pass>>
                Herald: "You convinced the court."
                <<set resolved = true>>
            <<fail>>
                Herald: "The court remains skeptical."
                <<set resolved = true>>
            <<endcheck>>
        ===
        title: AmbientEcho
        location: Hall
        ambient: true
        ---
        <<match (faction, mood)>>
        <<case (Guild, Calm)>>
            Echo: "Quiet hall."
        <<default>>
            Echo: "Shifting hall."
        <<endmatch>>
        ===
    "#;
    let ast = parse_program(src).expect("parse stats/blindspots program");
    let prog = compile_program(&ast).expect("compile stats/blindspots program");

    // 1. Emit & verify `stats` SIVI certificates (policy DTMC + MDP min + MDP max).
    let stats_bundle = emit_stats_certificates(&prog, StatsConfig::default(), None)
        .expect("emit stats certificates");
    assert_eq!(stats_bundle.certificates.len(), 3);
    assert_bundle_valid_both(&stats_bundle, "stats_sivi");

    // 2. Emit & verify `blindspots` ForwardAbsorption certificates (regular + ambient tables).
    let bs_bundle = emit_blindspots_certificates(&prog, BlindspotConfig::default())
        .expect("emit blindspots certificates");
    assert_eq!(bs_bundle.certificates.len(), 2);
    // Verify the first table (`Herald`) really has an empty `default_or_full_wildcard` category
    // with exact `claim_hi[2] == 0`!
    let Certificate::ForwardAbsorption(herald_cert) = &bs_bundle.certificates[0] else {
        panic!("expected ForwardAbsorptionCert");
    };
    assert_eq!(herald_cert.claim_hi[2], Rat::ZERO, "empty default category must have exact 0 upper bound");
    assert_bundle_valid_both(&bs_bundle, "blindspots_forward_absorption");
}

#[test]
fn cert_3_cyclic_mdp_with_mec_and_prob0_sink() {
    // 4-state MDP:
    //   s0 (init):
    //     act 0: stay in MEC {s0, s1} -> s1 with prob 1
    //     act 1: leave MEC -> s2 (target) with prob 1/3, s3 (Prob0 sink) with prob 2/3
    //   s1:
    //     act 0: loop back to s0 with prob 1
    //   s2: target (absorbing)
    //   s3: Prob0 self-loop (prob 1 to s3)
    //
    // Exact values at s0:
    //   P_max(F {s2}) = 1/3
    //   P_min(F {s2}) = 0 (stay in {s0, s1} MEC forever!)
    let mdp = ExactMdp::from_raw_actions(
        4,
        vec![0],
        vec![
            vec![
                vec![RatEdge { target: 1, prob: Rat::ONE }],
                vec![
                    RatEdge { target: 2, prob: Rat::new(1, 3).unwrap() },
                    RatEdge { target: 3, prob: Rat::new(2, 3).unwrap() },
                ],
            ],
            vec![vec![RatEdge { target: 0, prob: Rat::ONE }]],
            vec![],
            vec![vec![RatEdge { target: 3, prob: Rat::ONE }]],
        ],
    );
    let target = vec![false, false, true, false];

    let max_cert = build_mdp_sivi_cert(
        "mec_pmax".into(),
        &mdp,
        &target,
        MdpOptMode::Max,
        1e-9,
        10_000,
        Some(ThresholdSpec {
            op: ThresholdOp::Ge,
            num: 333,
            den: 1000,
        }),
    )
    .expect("build P_max cert on MEC MDP");
    let third = Rat::new(1, 3).unwrap();
    assert!(max_cert.lo[0].checked_le(third).unwrap());
    assert!(third.checked_le(max_cert.hi[0]).unwrap());

    let min_cert = build_mdp_sivi_cert(
        "mec_pmin".into(),
        &mdp,
        &target,
        MdpOptMode::Min,
        1e-9,
        10_000,
        Some(ThresholdSpec {
            op: ThresholdOp::Le,
            num: 0,
            den: 1,
        }),
    )
    .expect("build P_min cert on MEC MDP");
    assert_eq!(min_cert.lo[0], Rat::ZERO);
    assert_eq!(min_cert.hi[0], Rat::ZERO);

    let bundle = CertificateBundle {
        schema_version: 1,
        source_command: "mec_test".into(),
        states_explored: 4,
        assumptions: Vec::new(),
        omitted_properties: Vec::new(),
        certificates: vec![
            Certificate::MdpSivi(max_cert),
            Certificate::MdpSivi(min_cert),
        ],
    };
    assert_bundle_valid_both(&bundle, "cyclic_mec_mdp");
}

#[test]
fn cert_4_adversarial_tamper_falsification_24_probes() {
    // --- Baseline valid certificates ---
    let base_safety = SafetyCert {
        label: "safe".into(),
        n: 2,
        init: vec![true, false],
        adj: vec![vec![1], vec![1]],
        prop: vec![true, true],
        inv: vec![true, true],
    };
    let base_refut = SafetyRefutationCert {
        label: "refut".into(),
        n: 2,
        init: vec![true, false],
        adj: vec![vec![1], vec![]],
        prop: vec![true, false],
        trace: vec![0, 1],
    };
    let base_ns = NoSoftlockCert {
        label: "ns".into(),
        n: 2,
        init: vec![true, false],
        adj: vec![vec![1], vec![]],
        ended: vec![false, true],
        goal: vec![false, true],
        inv: vec![true, true],
        win: vec![true, true],
        rank: vec![1, 0],
    };
    // 3-state MDP: s0 -> (1/2 s1, 1/2 s2) or (1 s0 self-loop); s1 = target; s2 = sink
    let base_pmax = MdpSiviCert {
        label: "pmax".into(),
        n: 3,
        init: vec![0],
        actions: vec![
            vec![
                vec![
                    RatEdge { target: 1, prob: Rat::new(1, 2).unwrap() },
                    RatEdge { target: 2, prob: Rat::new(1, 2).unwrap() },
                ],
                vec![RatEdge { target: 0, prob: Rat::ONE }],
            ],
            vec![],
            vec![vec![RatEdge { target: 2, prob: Rat::ONE }]],
        ],
        target: vec![false, true, false],
        mode: MdpOptMode::Max,
        lo: vec![Rat::new(1, 2).unwrap(), Rat::ONE, Rat::ZERO],
        hi: vec![Rat::new(1, 2).unwrap(), Rat::ONE, Rat::ZERO],
        policy: vec![0, 0, 0],
        rank: vec![1, 0, 0],
        threshold: Some(ThresholdSpec { op: ThresholdOp::Ge, num: 1, den: 2 }),
    };
    // 3-state MDP for P_min: s0 has 2 actions: (1/2 s1, 1/2 s2) and (3/4 s1, 1/4 s2) => P_min(s0) = 1/2
    let base_pmin = MdpSiviCert {
        label: "pmin".into(),
        n: 3,
        init: vec![0],
        actions: vec![
            vec![
                vec![
                    RatEdge { target: 1, prob: Rat::new(1, 2).unwrap() },
                    RatEdge { target: 2, prob: Rat::new(1, 2).unwrap() },
                ],
                vec![
                    RatEdge { target: 1, prob: Rat::new(3, 4).unwrap() },
                    RatEdge { target: 2, prob: Rat::new(1, 4).unwrap() },
                ],
            ],
            vec![],
            vec![vec![RatEdge { target: 2, prob: Rat::ONE }]],
        ],
        target: vec![false, true, false],
        mode: MdpOptMode::Min,
        lo: vec![Rat::new(1, 2).unwrap(), Rat::ONE, Rat::ZERO],
        hi: vec![Rat::new(1, 2).unwrap(), Rat::ONE, Rat::ZERO],
        policy: vec![0, 0, 0],
        rank: vec![1, 0, 0],
        threshold: Some(ThresholdSpec { op: ThresholdOp::Le, num: 1, den: 2 }),
    };
    // 2-state absorbing chain with recurrent loop (`nu(0) = 7/4`, `rem = 1/8`) and empty cat 1.
    let base_fwd = build_forward_absorption_cert(
        "fwd".into(),
        vec!["hit".into(), "empty".into()],
        vec![Rat::ONE],
        vec![Rat::ZERO, Rat::ZERO],
        vec![vec![RatEdge { target: 0, prob: Rat::new(1, 2).unwrap() }]],
        vec![vec![RatEdge { target: 0, prob: Rat::new(1, 2).unwrap() }]],
        1e-6,
        100,
    )
    .expect("build valid base forward cert");

    // Confirm all 6 baselines pass both Lean & Rust first!
    assert_bundle_valid_both(
        &CertificateBundle {
            schema_version: 1,
            source_command: "baseline".into(),
            states_explored: 3,
            assumptions: Vec::new(),
            omitted_properties: Vec::new(),
            certificates: vec![
                Certificate::Safety(base_safety.clone()),
                Certificate::SafetyRefutation(base_refut.clone()),
                Certificate::NoSoftlock(base_ns.clone()),
                Certificate::MdpSivi(base_pmax.clone()),
                Certificate::MdpSivi(base_pmin.clone()),
                Certificate::ForwardAbsorption(base_fwd.clone()),
            ],
        },
        "tamper_baselines",
    );

    // --- 24 Adversarial Tamper Probes (every single one MUST be rejected by BOTH Lean & Rust) ---

    // Probe 1: SafetyCert drops an initial state from `inv`
    let mut t = base_safety.clone();
    t.inv[0] = false;
    assert_cert_rejected_both(Certificate::Safety(t), "1_safety_drop_init");

    // Probe 2: SafetyCert drops step-closed successor from `inv`
    let mut t = base_safety.clone();
    t.inv[1] = false;
    assert_cert_rejected_both(Certificate::Safety(t), "2_safety_escape_edge");

    // Probe 3: SafetyCert includes a `¬P` state in `inv`
    let mut t = base_safety.clone();
    t.prop[1] = false;
    assert_cert_rejected_both(Certificate::Safety(t), "3_safety_violates_prop");

    // Probe 4: SafetyRefutationCert starts at non-initial state
    let mut t = base_refut.clone();
    t.trace = vec![1];
    assert_cert_rejected_both(Certificate::SafetyRefutation(t), "4_refut_non_init_start");

    // Probe 5: SafetyRefutationCert uses nonexistent edge
    let mut t = base_refut.clone();
    t.adj[0] = vec![];
    assert_cert_rejected_both(Certificate::SafetyRefutation(t), "5_refut_fake_edge");

    // Probe 6: SafetyRefutationCert ends at a state where P holds
    let mut t = base_refut.clone();
    t.prop[1] = true;
    assert_cert_rejected_both(Certificate::SafetyRefutation(t), "6_refut_ends_in_P");

    // Probe 7: NoSoftlockCert cyclic fake ranking (`rank(0)=1, rank(1)=1`, no goal)
    let t = NoSoftlockCert {
        label: "ns_cycle".into(),
        n: 2,
        init: vec![true, false],
        adj: vec![vec![1], vec![0]],
        ended: vec![false, false],
        goal: vec![false, false],
        inv: vec![true, true],
        win: vec![true, true],
        rank: vec![1, 1],
    };
    assert_cert_rejected_both(Certificate::NoSoftlock(t), "7_nosoftlock_cyclic_rank");

    // Probe 8: NoSoftlockCert omits non-ended state from `win`
    let mut t = base_ns.clone();
    t.win[0] = false;
    assert_cert_rejected_both(Certificate::NoSoftlock(t), "8_nosoftlock_missing_win");

    // Probe 9: NoSoftlockCert non-inductive `inv`
    let mut t = base_ns.clone();
    t.inv[1] = false;
    assert_cert_rejected_both(Certificate::NoSoftlock(t), "9_nosoftlock_non_inductive_inv");

    // Probe 10: CRITICAL ANTI-FM-THEATER PROBE — fake `lo = 1` on non-target self-loop/MEC!
    // Satisfies `lo(s) <= 1 * lo(s)` numerically, MUST be caught by well-founded `rank`!
    let mut t = base_pmax.clone();
    t.lo[0] = Rat::ONE;
    t.hi[0] = Rat::ONE;
    t.policy[0] = 1; // self-loop action `s0 -> s0` with prob 1!
    t.rank[0] = 5;
    t.threshold = None;
    assert_cert_rejected_both(Certificate::MdpSivi(t), "10_pmax_fake_lo_1_on_self_loop_mec");

    // Probe 11: P_max inflated `lo` by `1/1000` above exact `1/2`
    let mut t = base_pmax.clone();
    t.lo[0] = Rat::new(501, 1000).unwrap();
    t.threshold = None;
    assert_cert_rejected_both(Certificate::MdpSivi(t), "11_pmax_inflated_lo");

    // Probe 12: P_max deflated `hi` by `1/1000` below exact `1/2`
    let mut t = base_pmax.clone();
    t.hi[0] = Rat::new(499, 1000).unwrap();
    t.threshold = None;
    assert_cert_rejected_both(Certificate::MdpSivi(t), "12_pmax_deflated_hi");

    // Probe 13: MDP transition row summing to `999/1000 != 1`
    let mut t = base_pmax.clone();
    t.actions[0][0][0].prob = Rat::new(499, 1000).unwrap();
    t.threshold = None;
    assert_cert_rejected_both(Certificate::MdpSivi(t), "13_mdp_non_stochastic_row");

    // Probe 14: Out-of-bounds witness policy index
    let mut t = base_pmax.clone();
    t.policy[0] = 99;
    t.threshold = None;
    assert_cert_rejected_both(Certificate::MdpSivi(t), "14_pmax_oob_policy");

    // Probe 15: Violated `>=` threshold (`501/1000 > 1/2`)
    let mut t = base_pmax.clone();
    t.threshold = Some(ThresholdSpec { op: ThresholdOp::Ge, num: 501, den: 1000 });
    assert_cert_rejected_both(Certificate::MdpSivi(t), "15_pmax_violated_ge_threshold");

    // Probe 16: P_min inflated `lo` (`3/4` works for action 1, violates action 0!)
    let mut t = base_pmin.clone();
    t.lo[0] = Rat::new(3, 4).unwrap();
    t.threshold = None;
    assert_cert_rejected_both(Certificate::MdpSivi(t), "16_pmin_inflated_lo_ignores_min_action");

    // Probe 17: P_min deflated `hi` below `1/2`
    let mut t = base_pmin.clone();
    t.hi[0] = Rat::new(499, 1000).unwrap();
    t.threshold = None;
    assert_cert_rejected_both(Certificate::MdpSivi(t), "17_pmin_deflated_hi");

    // Probe 18: P_min violated `<=` threshold (`1/2 > 499/1000`)
    let mut t = base_pmin.clone();
    t.threshold = Some(ThresholdSpec { op: ThresholdOp::Le, num: 499, den: 1000 });
    assert_cert_rejected_both(Certificate::MdpSivi(t), "18_pmin_violated_le_threshold");

    // Probe 19: ForwardAbsorption inflated `nu` violating `mu_rem >= 0`
    let mut t = base_fwd.clone();
    t.nu[0] = Rat::new(3, 1).unwrap(); // Exact occupation is 2; 3 gives mu_rem = 1 + 3/2 - 3 = -1/2 < 0!
    assert_cert_rejected_both(Certificate::ForwardAbsorption(t), "19_fwd_negative_mu_rem");

    // Probe 20: ForwardAbsorption inflated `acc[0]` exceeding `alpha_abs + nu * R`
    let mut t = base_fwd.clone();
    t.acc[0] = t.acc[0].checked_add(Rat::new(1, 1000).unwrap()).unwrap();
    assert_cert_rejected_both(Certificate::ForwardAbsorption(t), "20_fwd_inflated_acc");

    // Probe 21: ForwardAbsorption under-reported `rem`
    let mut t = base_fwd.clone();
    t.rem = Rat::ZERO; // True rem > 0 for truncated nu!
    if !base_fwd.rem.is_zero() {
        assert_cert_rejected_both(Certificate::ForwardAbsorption(t), "21_fwd_underreported_rem");
    } else {
        // Construct an explicitly truncated forward cert with rem = 1/8 and tamper rem to 0!
        let mut trunc = ForwardAbsorptionCert {
            label: "fwd_trunc".into(),
            n: 1,
            m: 2,
            category_labels: vec!["hit".into(), "empty".into()],
            alpha: vec![Rat::ONE],
            alpha_abs: vec![Rat::ZERO, Rat::ZERO],
            q_edges: vec![vec![RatEdge { target: 0, prob: Rat::new(1, 2).unwrap() }]],
            r_edges: vec![vec![RatEdge { target: 0, prob: Rat::new(1, 2).unwrap() }]],
            nu: vec![Rat::new(7, 4).unwrap()],
            acc: vec![Rat::new(7, 8).unwrap(), Rat::ZERO],
            rem: Rat::new(1, 8).unwrap(),
            claim_lo: vec![Rat::new(7, 8).unwrap(), Rat::ZERO],
            claim_hi: vec![Rat::ONE, Rat::ZERO],
        };
        assert_bundle_valid_both(
            &CertificateBundle {
                schema_version: 1,
                source_command: "trunc_ok".into(),
                states_explored: 1,
                assumptions: Vec::new(),
                omitted_properties: Vec::new(),
                certificates: vec![Certificate::ForwardAbsorption(trunc.clone())],
            },
            "trunc_fwd_baseline",
        );
        trunc.rem = Rat::ZERO;
        assert_cert_rejected_both(Certificate::ForwardAbsorption(trunc), "21_fwd_underreported_rem");
    }

    // Probe 22: CRITICAL EMPTY-CATEGORY RESIDUAL INFLATION (`claim_hi[1] > 0` on empty cat!)
    let mut t = base_fwd.clone();
    t.claim_hi[1] = Rat::new(1, 1000).unwrap();
    assert_cert_rejected_both(Certificate::ForwardAbsorption(t), "22_fwd_empty_cat_residual_inflation");

    // Probe 23: ForwardAbsorption row sum > 1 (`Q + R = 11/10`)
    let mut t = base_fwd.clone();
    t.q_edges[0][0].prob = Rat::new(6, 10).unwrap();
    assert_cert_rejected_both(Certificate::ForwardAbsorption(t), "23_fwd_super_stochastic_row");

    // Probe 24: ForwardAbsorption initial mass > 1
    let mut t = base_fwd.clone();
    t.alpha_abs[0] = Rat::new(1, 10).unwrap();
    assert_cert_rejected_both(Certificate::ForwardAbsorption(t), "24_fwd_init_mass_gt_1");
}

#[test]
fn cert_5_truncation_fails_closed() {
    let jugs_path = workspace_root().join("examples/benchmarks/water_jugs.jaq");
    let ast = parse_program_file(&jugs_path).expect("parse water_jugs.jaq");
    let prog = compile_program(&ast).expect("compile water_jugs.jaq");

    let err_check = emit_check_certificates(
        &prog,
        CheckOptions {
            max_states: 2,
            use_symmetry: false,
            use_por: false,
        },
    )
    .expect_err("truncated check must fail closed");
    assert!(err_check.contains("truncated"));

    let err_stats = emit_stats_certificates(
        &prog,
        StatsConfig {
            max_states: 2,
            ..StatsConfig::default()
        },
        None,
    )
    .expect_err("truncated stats must fail closed");
    assert!(err_stats.contains("truncated"));

    let err_bs = emit_blindspots_certificates(
        &prog,
        BlindspotConfig {
            max_states: 2,
            ..BlindspotConfig::default()
        },
    )
    .expect_err("truncated blindspots must fail closed");
    assert!(err_bs.contains("truncated"));
}

#[test]
fn cert_6_runtime_violations_fail_closed_across_all_emitters() {
    // Invariant holds on all surviving states, while `CrashOverflow` triggers BoundsOverflow
    // (dropping that transition from StateGraph). All 3 emitters MUST refuse to certify.
    let src = r#"
        state {
            x: int[0..2] = 2;
        }
        action CrashOverflow() {
            modifies x;
            x = x + 1;
        }
        invariant AlwaysValid: x >= 0 && x <= 2;
    "#;
    let ast = parse_program(src).expect("parse overflow program");
    let prog = compile_program(&ast).expect("compile overflow program");

    let err_check = emit_check_certificates(&prog, CheckOptions::default())
        .expect_err("runtime violation must fail closed in emit_check_certificates");
    assert!(err_check.contains("runtime contract violation"), "got: {err_check}");

    let err_stats = emit_stats_certificates(&prog, StatsConfig::default(), None)
        .expect_err("runtime violation must fail closed in emit_stats_certificates");
    assert!(err_stats.contains("runtime contract violation"), "got: {err_stats}");

    let err_bs = emit_blindspots_certificates(&prog, BlindspotConfig::default())
        .expect_err("runtime violation must fail closed in emit_blindspots_certificates");
    assert!(err_bs.contains("runtime contract violation"), "got: {err_bs}");
}

#[test]
fn cert_7_failing_prob_threshold_emits_refutation_and_unverified_sivi_fails_closed() {
    // True reach probability of `won` is exactly 1/2.
    // 1. Both `prob_max >= 9/10` and `prob_min <= 1/4` are strictly refuted and emit
    //    `MdpSiviRefutation` certificates verified by BOTH Lean and Rust.
    let src = r#"
        state {
            done: bool = false;
            won: bool = false;
        }
        action Flip() {
            requires !done;
            modifies done, won;
            nondet {
                Heads weight 1 => { done = true; won = true; }
                Tails weight 1 => { done = true; won = false; }
            }
        }
        prob_max TooHigh: won >= 9/10;
        prob_min TooLow: won <= 1/4;
    "#;
    let ast = parse_program(src).expect("parse failing prob program");
    let prog = compile_program(&ast).expect("compile failing prob program");
    let bundle = emit_check_certificates(&prog, CheckOptions::default())
        .expect("emit check bundle for failing prob thresholds");
    assert_eq!(bundle.certificates.len(), 2);
    assert!(bundle.omitted_properties.is_empty());
    for cert in &bundle.certificates {
        assert!(
            matches!(cert, Certificate::MdpSiviRefutation(_)),
            "expected MdpSiviRefutation for strictly failing threshold, got {:?}",
            cert.kind_str()
        );
    }
    assert_bundle_valid_both(&bundle, "prob_threshold_refutations");

    // 2. Converting the refuted cert back into a positive `MdpSivi` with the failing threshold
    //    MUST fail closed in both Lean and Rust (never accepted as passing).
    if let Certificate::MdpSiviRefutation(ref r) = bundle.certificates[0] {
        let bogus_pass = Certificate::MdpSivi(MdpSiviCert {
            label: r.label.clone(),
            n: r.n,
            init: r.init.clone(),
            actions: r.actions.clone(),
            target: r.target.clone(),
            mode: r.mode,
            lo: r.lo.clone(),
            hi: r.hi.clone(),
            policy: r.policy.clone(),
            rank: r.rank.clone(),
            threshold: Some(r.threshold),
        });
        assert_cert_rejected_both(bogus_pass, "failing_threshold_as_positive_mdp_sivi");
    }
}

#[test]
fn cert_8_total_property_accounting_and_assumptions_visibility() {
    // Mixes: passing invariant (`Safety`), failing no_softlock (`NoSoftlockRefutation`),
    // passing deadlock_free (`DeadlockFree`), and passing temporal (`omitted_properties`),
    // plus an explicit `assume` tracked in `bundle.assumptions`.
    let src = r#"
        state {
            step: int[0..2] = 0;
            won: bool = false;
            stuck: bool = false;
        }
        action BadMove() {
            requires step == 0;
            modifies step, stuck;
            assume step >= 0;
            step = 1;
            stuck = true;
        }
        action Win() {
            requires step == 0;
            modifies step, won;
            step = 2;
            won = true;
        }
        invariant InRange: step >= 0 && step <= 2;
        no_softlock MustWin: AG(EF(won));
        deadlock_free NoDeadlock unless (won || stuck);
        temporal EventuallyDone: eventually (won || stuck);
    "#;
    let ast = parse_program(src).expect("parse accounting program");
    let prog = compile_program(&ast).expect("compile accounting program");
    let bundle = emit_check_certificates(&prog, CheckOptions::default())
        .expect("emit check bundle with mixed properties");

    assert_eq!(
        bundle.certificates.len() + bundle.omitted_properties.len(),
        prog.properties.len(),
        "every IrProperty must be either certified or explicitly listed in omitted_properties"
    );
    assert_eq!(bundle.certificates.len(), 3);
    assert_eq!(bundle.omitted_properties.len(), 1);
    assert!(
        bundle
            .certificates
            .iter()
            .any(|c| matches!(c, Certificate::NoSoftlockRefutation(_))),
        "failing no_softlock must emit NoSoftlockRefutation"
    );
    assert!(
        bundle
            .certificates
            .iter()
            .any(|c| matches!(c, Certificate::DeadlockFree(_))),
        "passing deadlock_free must emit DeadlockFree"
    );
    assert_eq!(bundle.omitted_properties[0].label, "temporal:EventuallyDone");
    assert_bundle_valid_both(&bundle, "cert_8_mixed_certs");
    assert_eq!(bundle.assumptions, prog.assumptions);
    assert!(!bundle.assumptions.is_empty());

    // Backward-compatible schema v1 deserialization without `assumptions` / `omitted_properties`.
    let legacy_json = r#"{
        "schema_version": 1,
        "source_command": "check",
        "states_explored": 1,
        "certificates": []
    }"#;
    let parsed: CertificateBundle =
        serde_json::from_str(legacy_json).expect("legacy v1 bundle parses cleanly");
    assert!(parsed.assumptions.is_empty());
    assert!(parsed.omitted_properties.is_empty());
}

#[test]
fn cert_9_lean_oracle_main_fails_closed_without_panic_on_malformed_and_deep_json() {
    let bin = oracle_path();

    // 1. Mismatched array lengths in verify_cert (must return structured JSON error, zero stderr panic).
    let bad_len_payload = serde_json::json!({
        "queries": [{
            "kind": "verify_cert",
            "cert_kind": "safety",
            "n": 3,
            "init": [true],
            "adj": [[0]],
            "prop": [true, true, true],
            "inv": [true, true, true]
        }]
    });
    let (st1, out1, err1) = jaquay_checker::cert::run_lean_oracle_batch(
        &bin,
        serde_json::to_vec(&bad_len_payload).unwrap(),
        20,
    )
    .expect("lean oracle ran");
    assert!(!st1.success(), "malformed cert length must fail closed");
    assert!(
        err1.is_empty(),
        "Main.lean must not panic on stderr: {}",
        String::from_utf8_lossy(&err1)
    );
    let j1: serde_json::Value = serde_json::from_slice(&out1).expect("structured JSON error");
    assert_eq!(j1["ok"].as_bool(), Some(false));
    assert!(j1["error"].as_str().unwrap_or("").contains("expected length"));

    // 2. Deeply nested CTL formula (> maxCtlDepth = 256) must fail closed via fuel bound.
    let mut deep = serde_json::json!({ "op": "atom", "id": 0 });
    for _ in 0..300 {
        deep = serde_json::json!({ "op": "not", "a": deep });
    }
    let deep_payload = serde_json::json!({
        "queries": [{
            "kind": "ctl",
            "n": 1,
            "init": [true],
            "edges": [],
            "atoms": [[true]],
            "formula": deep
        }]
    });
    let (st2, out2, err2) = jaquay_checker::cert::run_lean_oracle_batch(
        &bin,
        serde_json::to_vec(&deep_payload).unwrap(),
        20,
    )
    .expect("lean oracle ran on deep CTL");
    assert!(!st2.success(), "excessively nested CTL must fail closed");
    assert!(
        err2.is_empty(),
        "Main.lean must not stack-overflow or panic on stderr: {}",
        String::from_utf8_lossy(&err2)
    );
    let j2: serde_json::Value = serde_json::from_slice(&out2).expect("structured JSON error");
    assert_eq!(j2["ok"].as_bool(), Some(false));
    assert!(
        j2["error"]
            .as_str()
            .unwrap_or("")
            .contains("maximum depth"),
        "expected depth error, got: {j2}"
    );
}

#[test]
fn cert_10_expanded_cert_kinds_end_to_end_and_adversarial_tamper_probes() {
    // 1. Failing deadlock_free + failing no_softlock + failing temporal (lasso + deadlock stem)
    let src = r#"
        state {
            s: int[0..3] = 0;
            done: bool = false;
        }
        action SpinA() {
            requires s == 0;
            modifies s;
            s = 1;
        }
        action SpinB() {
            requires s == 1;
            modifies s;
            s = 0;
        }
        action EnterDeadlock() {
            requires s == 0;
            modifies s;
            s = 2;
        }
        action Win() {
            requires s == 1;
            modifies s, done;
            s = 3;
            done = true;
        }
        deadlock_free NeverStuck unless done;
        no_softlock ReachDone: AG (!done => EF done);
        temporal AlwaysSpinEventuallyDone: weak_fair(SpinA) => eventually done;
        temporal LeadsToDone: (s == 1) ~> done;
    "#;
    let ast = parse_program(src).expect("parse expanded cert program");
    let prog = compile_program(&ast).expect("compile expanded cert program");
    let bundle = emit_check_certificates(&prog, CheckOptions::default())
        .expect("emit expanded refutation certs");
    assert_eq!(bundle.certificates.len(), 4);
    assert!(bundle.omitted_properties.is_empty());
    assert!(
        bundle
            .certificates
            .iter()
            .any(|c| matches!(c, Certificate::DeadlockFreeRefutation(_))),
        "expected DeadlockFreeRefutation"
    );
    assert!(
        bundle
            .certificates
            .iter()
            .any(|c| matches!(c, Certificate::NoSoftlockRefutation(_))),
        "expected NoSoftlockRefutation"
    );
    assert!(
        bundle.certificates.iter().any(|c| matches!(
            c,
            Certificate::FairLassoRefutation(_) | Certificate::DeadlockStemRefutation(_)
        )),
        "expected LTL refutation cert"
    );
    assert_bundle_valid_both(&bundle, "expanded_refutations");

    // 2. Cyclic-only fair lasso refutation for both `eventually` and `leads_to` (no deadlocks).
    let lasso_src = r#"
        state {
            s: int[0..2] = 0;
            done: bool = false;
        }
        action StepA() {
            requires s == 0;
            modifies s;
            s = 1;
        }
        action StepB() {
            requires s == 1;
            modifies s;
            s = 0;
        }
        action Finish() {
            requires s == 1;
            modifies s, done;
            s = 2;
            done = true;
        }
        temporal EvDone: weak_fair(StepA) => eventually done;
        temporal OneLeadsDone: weak_fair(StepA) => ((s == 1) ~> done);
    "#;
    let last = parse_program(lasso_src).expect("parse lasso program");
    let lprog = compile_program(&last).expect("compile lasso program");
    let lbundle = emit_check_certificates(&lprog, CheckOptions::default())
        .expect("emit fair lasso refutation certs");
    assert_eq!(lbundle.certificates.len(), 2);
    assert!(
        lbundle
            .certificates
            .iter()
            .all(|c| matches!(c, Certificate::FairLassoRefutation(_))),
        "expected both temporal properties to emit FairLassoRefutation"
    );
    assert_bundle_valid_both(&lbundle, "fair_lasso_refutations");

    // 3. Adversarial tamper probes for every new certificate kind (MUST fail BOTH Lean & Rust).
    if let Some(Certificate::NoSoftlockRefutation(nsr)) = bundle
        .certificates
        .iter()
        .find(|c| matches!(c, Certificate::NoSoftlockRefutation(_)))
    {
        let bad = *nsr.trace.last().unwrap();
        let mut t = nsr.clone();
        t.goal[bad] = true;
        assert_cert_rejected_both(
            Certificate::NoSoftlockRefutation(t),
            "ns_refut_goal_inside_trap",
        );

        let mut t2 = nsr.clone();
        t2.ended[bad] = true;
        assert_cert_rejected_both(
            Certificate::NoSoftlockRefutation(t2),
            "ns_refut_ended_bad_state",
        );

        let mut t3 = nsr.clone();
        if let Some(non_trap) = t3.trap.iter().position(|&b| !b) {
            t3.adj[bad].push(non_trap);
            assert_cert_rejected_both(
                Certificate::NoSoftlockRefutation(t3),
                "ns_refut_leaking_trap_edge",
            );
        }
    }

    if let Some(Certificate::DeadlockFreeRefutation(dfr)) = bundle
        .certificates
        .iter()
        .find(|c| matches!(c, Certificate::DeadlockFreeRefutation(_)))
    {
        let bad = *dfr.trace.last().unwrap();
        let mut t = dfr.clone();
        t.unless[bad] = true;
        assert_cert_rejected_both(
            Certificate::DeadlockFreeRefutation(t),
            "df_refut_bad_is_unless",
        );

        let mut t2 = dfr.clone();
        t2.adj[bad].push(bad);
        assert_cert_rejected_both(
            Certificate::DeadlockFreeRefutation(t2),
            "df_refut_bad_has_successor",
        );
    }

    let bad_df = jaquay_checker::DeadlockFreeCert {
        label: "bad_df".into(),
        n: 2,
        init: vec![true, false],
        adj: vec![vec![1], vec![]],
        unless: vec![false, false],
        inv: vec![true, true],
    };
    assert_cert_rejected_both(
        Certificate::DeadlockFree(bad_df),
        "df_deadlocked_state_in_inv",
    );

    if let Certificate::FairLassoRefutation(fl) = &lbundle.certificates[0] {
        let cyc_state = fl.cycle[0][0];
        let taken_acts: std::collections::HashSet<usize> =
            fl.cycle.iter().map(|&[_, a]| a).collect();
        if let Some(&[_, untaken_act, _]) = fl
            .edges
            .iter()
            .find(|&&[u, a, _]| u == cyc_state && !taken_acts.contains(&a))
        {
            let mut t = fl.clone();
            t.fairness.push(jaquay_checker::CertFairClause {
                kind: "strong".into(),
                acts: vec![untaken_act],
            });
            assert_cert_rejected_both(
                Certificate::FairLassoRefutation(t),
                "fair_lasso_violates_strong_fairness",
            );
        }

        let mut t2 = fl.clone();
        t2.q[cyc_state] = true;
        assert_cert_rejected_both(
            Certificate::FairLassoRefutation(t2),
            "fair_lasso_hits_q_on_cycle",
        );
    }
}
