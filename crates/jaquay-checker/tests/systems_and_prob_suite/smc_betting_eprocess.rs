//! Independent severe verification oracles for Issue #15:
//! Anytime-valid sequential Statistical Model Checking (Betting E-Processes, Waudby-Smith–Ramdas
//! Confidence Sequences, conservative horizon truncation, and `HostStateOracle` integration).

use jaquay_checker::{
    BettingEProcess, ConfidenceSequence, HostStateOracle, HostViolation, PolicyKind, SmcConfig,
    SmcVerdict, StatsConfig, TestDirection, analyze_program_stats, replay_combined_trace,
    smc_program, smc_program_with_oracle,
};
use jaquay_ir::{CompiledProgram, IrExpr, StepOutput, TransitionLabel, WorldState, compile_program};
use jaquay_lang::{parse_program, parse_program_file};
use std::path::Path;

fn sm64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn unit_f64(state: &mut u64) -> f64 {
    ((sm64(state) >> 11) as f64) * (1.0 / ((1u64 << 53) as f64))
}

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("parse program");
    compile_program(&ast).expect("compile program")
}

fn compile_bool_expr(src: &str, expr_src: &str) -> IrExpr {
    let full = format!("{src}\ninvariant __test_expr: {expr_src};");
    let prog = compile_src(&full);
    match prog.properties.last().expect("expr property") {
        jaquay_ir::IrProperty::Invariant { expr, .. } => expr.clone(),
        _ => unreachable!(),
    }
}

/// Oracle 1: Adversarial continuous optional-stopping stress test verifying Ville's inequality
/// (`P(exists t: p not in CS_t) <= alpha`), strict running-intersection monotonicity, and
/// `O(1/t)` boundary tightening at `p = 0` and `p = 1`.
#[test]
fn oracle_1_ville_inequality_adversarial_optional_stopping() {
    let alpha = 0.05;
    let trials = 200usize;
    let horizon = 250usize;
    let mut rng = 0xfeed_face_cafe_babe_u64;

    for &p in &[0.0, 0.005, 0.05, 0.25, 0.5, 0.95, 1.0] {
        let mut miscovered = 0usize;
        for _ in 0..trials {
            let mut cs = ConfidenceSequence::new(alpha).expect("valid alpha");
            let mut prev_lo = 0.0f64;
            let mut prev_hi = 1.0f64;
            let mut failed = false;

            for _t in 1..=horizon {
                let x = if unit_f64(&mut rng) < p { 1.0 } else { 0.0 };
                cs.update(x);
                let iv = cs.interval();
                // Hard-Core Invariant I2: monotone shrinking inside [0, 1]
                assert!(
                    iv.lo >= prev_lo - 1e-12 && iv.hi <= prev_hi + 1e-12,
                    "CS failed monotonicity at p={p}: [{}, {}] vs prev [{}, {}]",
                    iv.lo,
                    iv.hi,
                    prev_lo,
                    prev_hi
                );
                assert!(0.0 <= iv.lo && iv.lo <= iv.hi && iv.hi <= 1.0);
                prev_lo = iv.lo;
                prev_hi = iv.hi;

                // Adversarial optional stopping: peek at EVERY step!
                if p < iv.lo || p > iv.hi {
                    failed = true;
                    break;
                }
            }
            if failed {
                miscovered += 1;
            }
        }
        // Under Ville's inequality, E[miscovered] <= alpha * trials = 10.
        // Assert generous 3-sigma ceiling (18/200 = 9%) to avoid flakiness while catching any
        // p-hacking / Gaussian approximation bug (which miscovers >40% under continuous peeking).
        assert!(
            miscovered <= 18,
            "anytime miscoverage at p={p} exceeded Ville bound: {miscovered}/{trials} (alpha={alpha})"
        );
    }

    // Boundary O(1/t) fast rate check at p = 0 and p = 1 (without NaN/log(0))
    let mut cs0 = ConfidenceSequence::new(0.05).unwrap();
    let mut cs1 = ConfidenceSequence::new(0.05).unwrap();
    for _ in 0..300 {
        cs0.update(0.0);
        cs1.update(1.0);
    }
    let iv0 = cs0.interval();
    let iv1 = cs1.interval();
    assert_eq!(iv0.lo, 0.0);
    assert!(
        iv0.hi < 0.04,
        "expected O(1/t) tightening at p=0, got [0, {}]",
        iv0.hi
    );
    assert_eq!(iv1.hi, 1.0);
    assert!(
        iv1.lo > 0.96,
        "expected O(1/t) tightening at p=1, got [{}, 1]",
        iv1.lo
    );

    // One-sided BettingEProcess null calibration & power check
    let mut power_proc = BettingEProcess::new(0.30, TestDirection::GreaterThanNull, 0.01).unwrap();
    let mut r2 = 0x1234_5678_9abc_def0_u64;
    for _ in 0..400 {
        let x = if unit_f64(&mut r2) < 0.60 { 1.0 } else { 0.0 };
        power_proc.update(x);
    }
    assert!(
        power_proc.rejected(),
        "expected rejection for true p=0.60 against H0: p<=0.30 (e={})",
        power_proc.e_value()
    );

    // Null Type-I error under continuous peeking at true p = 0.50 against H0: p <= 0.50
    let mut null_false_rejects = 0usize;
    for _ in 0..200 {
        let mut proc = BettingEProcess::new(0.50, TestDirection::GreaterThanNull, 0.05).unwrap();
        for _ in 0..250 {
            let x = if unit_f64(&mut r2) < 0.50 { 1.0 } else { 0.0 };
            proc.update(x);
            if proc.rejected() {
                null_false_rejects += 1;
                break;
            }
        }
    }
    assert!(
        null_false_rejects <= 18,
        "BettingEProcess null false rejections exceeded alpha=0.05: {null_false_rejects}/200"
    );
}

/// Oracle 2: Differential Exact-DTMC (`stats.rs`) vs. SMC (`smc.rs`) oracle across showcase worlds
/// and a weighted `nondet` + `prob 2/5` inline check world, plus early stopping and bit-determinism.
#[test]
fn oracle_2_differential_exact_dtmc_vs_smc() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");

    // 2a. Deck of Fates (exact hypergeometric sampling without replacement)
    let deck_path = repo_root.join("examples/showcase/deck_of_fates.jaq");
    let deck_ast = parse_program_file(&deck_path).expect("parse deck_of_fates");
    let deck_prog = compile_program(&deck_ast).expect("compile deck_of_fates");
    let omen_var = deck_prog
        .vars
        .iter()
        .find(|v| v.name == "omen")
        .expect("omen var");
    let vars = vec![(
        omen_var.name.clone(),
        IrExpr::Var(omen_var.id),
        omen_var.ty.clone(),
    )];
    let exact_deck = analyze_program_stats(
        &deck_prog,
        StatsConfig::default(),
        None,
        None,
        &vars,
    )
    .expect("exact deck stats");
    let smc_deck = smc_program(
        &deck_prog,
        SmcConfig {
            max_samples: 2_500,
            max_steps: 64,
            alpha: 0.005,
            seed: 777,
            policy: PolicyKind::Uniform,
            target_half_width: None,
            stop_when_properties_decided: false,
        },
        None,
        None,
        &vars,
    )
    .expect("smc deck stats");
    assert_eq!(exact_deck.outcome_masses.len(), 4);
    assert_eq!(smc_deck.horizon_truncated_rollouts, 0);
    for exact_om in &exact_deck.outcome_masses {
        let smc_om = smc_deck
            .outcome_masses
            .iter()
            .find(|m| m.tuple == exact_om.tuple)
            .expect("smc should observe every positive-mass omen");
        let true_p = exact_om.policy_prob.mid();
        assert!(
            smc_om.cs_lo <= true_p && true_p <= smc_om.cs_hi,
            "deck_of_fates omen {:?}: exact {true_p} outside CS [{}, {}]",
            exact_om.tuple,
            smc_om.cs_lo,
            smc_om.cs_hi
        );
    }

    // 2b. Glass Parliament (braided convergence + ambient bystanders + match arms)
    // Note: navmap edges remain open after voting, so outcome mass is measured at `voted`.
    let gp_path = repo_root.join("examples/showcase/glass_parliament.jaq");
    let gp_ast = parse_program_file(&gp_path).expect("parse glass_parliament");
    let gp_prog = compile_program(&gp_ast).expect("compile glass_parliament");
    let ruling_var = gp_prog
        .vars
        .iter()
        .find(|v| v.name == "ruling")
        .expect("ruling var");
    let voted_var = gp_prog
        .vars
        .iter()
        .find(|v| v.name == "voted")
        .expect("voted var");
    let voted_expr = IrExpr::Var(voted_var.id);
    let gp_vars = vec![(
        ruling_var.name.clone(),
        IrExpr::Var(ruling_var.id),
        ruling_var.ty.clone(),
    )];
    let exact_gp = analyze_program_stats(
        &gp_prog,
        StatsConfig::default(),
        None,
        Some(("voted", &voted_expr)),
        &gp_vars,
    )
    .expect("exact gp stats");
    assert_eq!(exact_gp.outcome_masses.len(), 8);
    let smc_gp = smc_program(
        &gp_prog,
        SmcConfig {
            max_samples: 2_500,
            max_steps: 128,
            alpha: 0.005,
            seed: 9001,
            policy: PolicyKind::Uniform,
            target_half_width: None,
            stop_when_properties_decided: false,
        },
        None,
        Some(("voted", &voted_expr)),
        &gp_vars,
    )
    .expect("smc gp stats");
    for exact_om in &exact_gp.outcome_masses {
        let smc_om = smc_gp
            .outcome_masses
            .iter()
            .find(|m| m.tuple == exact_om.tuple)
            .expect("smc should observe every glass_parliament ruling");
        let true_p = exact_om.policy_prob.mid();
        assert!(
            smc_om.cs_lo <= true_p && true_p <= smc_om.cs_hi,
            "glass_parliament ruling {:?}: exact {true_p} outside CS [{}, {}]",
            exact_om.tuple,
            smc_om.cs_lo,
            smc_om.cs_hi
        );
    }

    // 2c. Weighted `nondet` + `prob 2/5` inline check + declarative `prob_min` / `prob_max`
    let weighted_src = r#"
enum Fate { Unset, Good, Bad }
region Chamber;
state {
    loc: region = Chamber;
    fate: Fate = Unset;
    done: bool = false;
    blessed: bool = false;
}
action CastLots() {
    requires !done && fate == Unset;
    modifies fate;
    nondet {
        Good weight 3 => { fate = Good; }
        Bad weight 1 => { fate = Bad; }
    }
}
title: Oracle
location: Chamber
requires: !done && fate != Unset
modifies: done, blessed
---
Oracle: Step forward. #line:o1
-> Receive Rite <<check RiteCheck prob 2/5>>
    <<pass>>
        <<set blessed = true>>
        <<set done = true>>
    <<fail>>
        <<set done = true>>
    <<endcheck>>
===
prob_min BlessedAboveTenPct: (done && blessed) >= 1/10;
prob_max BlessedBelowTwentyPct: (done && blessed) <= 1/5;
"#;
    // Exact probability of (done && blessed) is 2/5 = 0.40!
    // Exact probability of (fate == Good && blessed) is (3/4)*(2/5) = 0.30!
    let w_prog = compile_src(weighted_src);
    let target_expr = compile_bool_expr(weighted_src, "done && fate == Good && blessed");
    let exact_w = analyze_program_stats(
        &w_prog,
        StatsConfig::default(),
        Some(("good_and_blessed", &target_expr)),
        None,
        &[],
    )
    .expect("exact weighted stats");
    let exact_p = exact_w.target_summary.unwrap().policy_prob.mid();
    assert!((exact_p - 0.30).abs() < 1e-6, "exact_p should be 0.30, got {exact_p}");

    // Test early stopping via `target_half_width`
    let cfg_early = SmcConfig {
        max_samples: 5_000,
        max_steps: 32,
        alpha: 0.01,
        seed: 2026,
        policy: PolicyKind::Uniform,
        target_half_width: Some(0.06),
        stop_when_properties_decided: false,
    };
    let smc_w_1 = smc_program(
        &w_prog,
        cfg_early,
        Some(("good_and_blessed", &target_expr)),
        None,
        &[],
    )
    .expect("smc weighted");
    let smc_w_2 = smc_program(
        &w_prog,
        cfg_early,
        Some(("good_and_blessed", &target_expr)),
        None,
        &[],
    )
    .expect("smc weighted repeat");

    // Bit-determinism (Invariant I5)
    assert_eq!(
        serde_json::to_string(&smc_w_1).unwrap(),
        serde_json::to_string(&smc_w_2).unwrap(),
        "SMC must be bit-deterministic for identical seed"
    );

    assert!(
        smc_w_1.stopped_early && smc_w_1.samples_run < cfg_early.max_samples,
        "expected early stop on half-width=0.06 (ran {} / {})",
        smc_w_1.samples_run,
        cfg_early.max_samples
    );
    let te = smc_w_1.target_estimate.as_ref().unwrap();
    assert!(
        te.cs_lo <= exact_p && exact_p <= te.cs_hi,
        "early-stopped CS [{}, {}] missed exact p={exact_p}",
        te.cs_lo,
        te.cs_hi
    );

    // Sequential hypothesis tests on true p = 0.40:
    // - BlessedAboveTenPct (>= 0.10) -> SequentialPass
    // - BlessedBelowTwentyPct (<= 0.20) -> SequentialFail
    let p_pass = smc_w_1
        .property_results
        .iter()
        .find(|p| p.name == "BlessedAboveTenPct")
        .unwrap();
    let p_fail = smc_w_1
        .property_results
        .iter()
        .find(|p| p.name == "BlessedBelowTwentyPct")
        .unwrap();
    assert_eq!(p_pass.verdict, SmcVerdict::SequentialPass);
    assert!(p_pass.e_value_pass >= 2.0 / cfg_early.alpha);
    assert_eq!(p_fail.verdict, SmcVerdict::SequentialFail);
    assert!(p_fail.e_value_fail >= 2.0 / cfg_early.alpha);
    assert_eq!(smc_w_1.verdict, SmcVerdict::SequentialFail);
}

/// Oracle 3: Conservative horizon-truncation soundness (Invariant I3).
/// On a slow cyclic chain whose true unbounded-horizon reachability is 1.0, tight `max_steps`
/// MUST widen `[cs_lo, cs_hi]` conservatively so true probability 1.0 stays enclosed and
/// `prob_max <= 1/2` never produces a false `SequentialPass`.
#[test]
fn oracle_3_conservative_horizon_truncation_soundness() {
    let src = r#"
region Corridor;
state {
    loc: region = Corridor;
    step_count: int[0..12] = 0;
    done: bool = false;
}
action Advance() {
    requires !done;
    modifies step_count, done;
    nondet {
        Progress weight 1 => {
            if step_count < 11 {
                step_count = step_count + 1;
            } else {
                step_count = 12;
                done = true;
            }
        }
        Stall weight 3 => {
            step_count = step_count;
        }
    }
}
prob_max FalseCap: done <= 1/2;
"#;
    let prog = compile_src(src);
    let target = compile_bool_expr(src, "done");

    // Case A: max_steps = 8 < 12 -> EVERY rollout truncates before `done` can ever be reached!
    let rep_all_trunc = smc_program(
        &prog,
        SmcConfig {
            max_samples: 400,
            max_steps: 8,
            alpha: 0.01,
            seed: 1337,
            policy: PolicyKind::Uniform,
            target_half_width: None,
            stop_when_properties_decided: false,
        },
        Some(("done", &target)),
        None,
        &[],
    )
    .expect("smc all truncated");
    assert_eq!(rep_all_trunc.horizon_truncated_rollouts, 400);
    let te = rep_all_trunc.target_estimate.as_ref().unwrap();
    assert_eq!(te.hits, 0);
    assert_eq!(te.cs_lo, 0.0);
    assert_eq!(
        te.cs_hi, 1.0,
        "conservative horizon truncation MUST keep cs_hi=1.0 when every rollout truncated"
    );
    assert_eq!(
        rep_all_trunc.property_results[0].verdict,
        SmcVerdict::Inconclusive,
        "horizon-truncated rollouts MUST NOT cause false SequentialPass on `done <= 1/2`"
    );

    // Case B: max_steps = 40 -> mixed completed + truncated rollouts; true p = 1.0 must remain inside CS!
    let rep_partial = smc_program(
        &prog,
        SmcConfig {
            max_samples: 500,
            max_steps: 40,
            alpha: 0.01,
            seed: 1337,
            policy: PolicyKind::Uniform,
            target_half_width: None,
            stop_when_properties_decided: false,
        },
        Some(("done", &target)),
        None,
        &[],
    )
    .expect("smc partial truncated");
    assert!(rep_partial.horizon_truncated_rollouts > 0);
    let te_p = rep_partial.target_estimate.as_ref().unwrap();
    assert!(
        te_p.cs_hi >= 1.0 - 1e-12,
        "partial horizon truncation must still enclose true unbounded p=1.0 (got [{}, {}])",
        te_p.cs_lo,
        te_p.cs_hi
    );
    assert_ne!(
        rep_partial.property_results[0].verdict,
        SmcVerdict::SequentialPass
    );
}

#[derive(Debug, Clone)]
struct LiveRpgHostState {
    agility_buff: bool,
    noise: u32,
    buffed_pick_succeeded: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum LiveRpgAction {
    ApplyAgilityBuff,
}

struct LiveRpgOracle {
    allow_buff: bool,
    high_pass_weight: f64,
    low_pass_weight: f64,
}

impl HostStateOracle for LiveRpgOracle {
    type HostState = LiveRpgHostState;
    type HostAction = LiveRpgAction;

    fn initial_state(&self, _prog: &CompiledProgram, _world: &WorldState) -> Self::HostState {
        LiveRpgHostState {
            agility_buff: false,
            noise: 0,
            buffed_pick_succeeded: false,
        }
    }

    fn enabled_actions(
        &self,
        _prog: &CompiledProgram,
        world: &WorldState,
        host: &Self::HostState,
    ) -> Vec<Self::HostAction> {
        if self.allow_buff && !host.agility_buff && world.dialogue.is_none() {
            vec![LiveRpgAction::ApplyAgilityBuff]
        } else {
            Vec::new()
        }
    }

    fn apply_host_action(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        host: &mut Self::HostState,
        action: &Self::HostAction,
    ) -> Result<(), String> {
        match action {
            LiveRpgAction::ApplyAgilityBuff => {
                host.agility_buff = true;
                Ok(())
            }
        }
    }

    fn chance_weight(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        host: &Self::HostState,
        label: &TransitionLabel,
    ) -> Option<f64> {
        if let TransitionLabel::ChooseDialogue { outcomes, .. } = label {
            let p_pass = if host.agility_buff {
                self.high_pass_weight
            } else {
                self.low_pass_weight
            };
            for o in outcomes {
                if o == "Lockpick::Pass" {
                    return Some(p_pass);
                }
                if o == "Lockpick::Fail" {
                    return Some(1.0 - p_pass);
                }
            }
        }
        None
    }

    fn on_jaq_step(
        &self,
        _prog: &CompiledProgram,
        _pre_world: &WorldState,
        step: &StepOutput,
        host: &mut Self::HostState,
    ) {
        for ev in &step.emitted_events {
            if ev == "AlarmTriggered" {
                host.noise += 1;
            }
            if ev == "VaultOpened" && host.agility_buff {
                host.buffed_pick_succeeded = true;
            }
        }
    }

    fn check_invariants(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        host: &Self::HostState,
    ) -> Vec<HostViolation> {
        if host.noise >= 2 {
            vec![HostViolation {
                name: "NoiseLimit".into(),
                detail: format!("host noise reached {}", host.noise),
            }]
        } else {
            Vec::new()
        }
    }

    fn check_witnesses(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        host: &Self::HostState,
    ) -> Vec<String> {
        if host.buffed_pick_succeeded {
            vec!["BuffedPickSucceeded".into()]
        } else {
            Vec::new()
        }
    }
}

struct BadWeightOracle;
impl HostStateOracle for BadWeightOracle {
    type HostState = ();
    type HostAction = ();
    fn initial_state(&self, _prog: &CompiledProgram, _world: &WorldState) {}
    fn enabled_actions(&self, _p: &CompiledProgram, _w: &WorldState, _h: &()) -> Vec<()> {
        Vec::new()
    }
    fn apply_host_action(&self, _p: &CompiledProgram, _w: &WorldState, _h: &mut (), _a: &()) -> Result<(), String> {
        Ok(())
    }
    fn chance_weight(&self, _p: &CompiledProgram, _w: &WorldState, _h: &(), _l: &TransitionLabel) -> Option<f64> {
        Some(f64::NAN)
    }
}

/// Oracle 4: Stateful `HostStateOracle` integration with live `chance_weight` override,
/// host `ALWAYS` violation detection + shrunk replayable trace, host `SOMETIMES` witness CS,
/// and exact-mode truncation fallback.
#[test]
fn oracle_4_host_state_oracle_chance_weight_and_truncated_space() {
    let src = r#"
region VaultDoor;
state {
    loc: region = VaultDoor;
    attempts: int[0..30] = 0;
    opened: bool = false;
    done: bool = false;
}
action Scout() {
    requires !done && attempts < 25;
    modifies attempts;
    attempts = attempts + 1;
}
title: PickVault
location: VaultDoor
requires: !done
modifies: opened, done, attempts
---
Door: A heavy brass tumbler awaits. #line:v1
-> Pick lock <<check Lockpick prob 1/2>>
    <<pass>>
        <<set opened = true>>
        <<set done = true>>
        <<emit VaultOpened>>
    <<fail>>
        <<emit AlarmTriggered>>
        <<if attempts < 2>>
            <<set attempts = attempts + 1>>
        <<else>>
            <<set done = true>>
        <<endif>>
    <<endcheck>>
===
"#;
    let prog = compile_src(src);
    let opened_expr = compile_bool_expr(src, "opened");

    // Verify exact stats truncates at max_states = 20 (fail-closed)
    let exact_trunc = analyze_program_stats(
        &prog,
        StatsConfig {
            max_states: 20,
            ..StatsConfig::default()
        },
        Some(("opened", &opened_expr)),
        None,
        &[],
    )
    .expect("exact stats call");
    assert!(exact_trunc.truncated);

    // Run SMC with `allow_buff = true` (high pass probability 0.90 once buffed)
    let oracle_high = LiveRpgOracle {
        allow_buff: true,
        high_pass_weight: 0.90,
        low_pass_weight: 0.15,
    };
    let rep_high = smc_program_with_oracle(
        &prog,
        SmcConfig {
            max_samples: 1_200,
            max_steps: 128,
            alpha: 0.01,
            seed: 555,
            policy: PolicyKind::Uniform,
            target_half_width: None,
            stop_when_properties_decided: false,
        },
        &oracle_high,
        Some(("opened", &opened_expr)),
        None,
        &[],
    )
    .expect("smc with high oracle");

    // Run SMC with `allow_buff = false` (low pass probability 0.15 always)
    let oracle_low = LiveRpgOracle {
        allow_buff: false,
        high_pass_weight: 0.90,
        low_pass_weight: 0.15,
    };
    let rep_low = smc_program_with_oracle(
        &prog,
        SmcConfig {
            max_samples: 1_200,
            max_steps: 128,
            alpha: 0.01,
            seed: 555,
            policy: PolicyKind::Uniform,
            target_half_width: None,
            stop_when_properties_decided: false,
        },
        &oracle_low,
        Some(("opened", &opened_expr)),
        None,
        &[],
    )
    .expect("smc with low oracle");

    let te_high = rep_high.target_estimate.as_ref().unwrap();
    let te_low = rep_low.target_estimate.as_ref().unwrap();
    assert!(
        te_high.cs_lo > te_low.cs_hi,
        "live HostStateOracle::chance_weight should cleanly separate high CS [{}, {}] above low CS [{}, {}]",
        te_high.cs_lo,
        te_high.cs_hi,
        te_low.cs_lo,
        te_low.cs_hi
    );

    // Host `ALWAYS` invariant violation (`NoiseLimit`) must be detected with shrunk replayable trace
    let noise_finding = rep_low
        .host_findings
        .iter()
        .find(|f| f.report.name == "NoiseLimit")
        .expect("should detect NoiseLimit host violation");
    assert!(noise_finding.report.trace_replayed);
    let replayed = replay_combined_trace(&prog, &oracle_low, &noise_finding.trace)
        .expect("shrunk host trace must replay cleanly");
    assert!(
        oracle_low
            .check_invariants(&prog, &replayed.world, &replayed.host)
            .iter()
            .any(|v| v.name == "NoiseLimit")
    );
    let hv_est = rep_low.host_violation_estimate.as_ref().unwrap();
    assert!(hv_est.cs_lo > 0.0, "host violation rate CS lower bound should be > 0");

    // Host `SOMETIMES` witness (`BuffedPickSucceeded`) must appear with positive CS in `rep_high`
    let witness_est = rep_high
        .host_witness_estimates
        .iter()
        .find(|w| w.label == "BuffedPickSucceeded")
        .expect("should track BuffedPickSucceeded witness");
    assert!(witness_est.cs_lo > 0.25);

    // Negative test: NaN host chance_weight must fail closed
    let bad_err = smc_program_with_oracle(
        &prog,
        SmcConfig {
            max_samples: 10,
            max_steps: 10,
            ..SmcConfig::default()
        },
        &BadWeightOracle,
        None,
        None,
        &[],
    );
    assert!(bad_err.is_err(), "NaN host chance_weight must fail closed");
}

/// Oracle 5: Config and parameter validation fail closed.
#[test]
fn oracle_5_config_validation_fail_closed() {
    assert!(ConfidenceSequence::new(0.0).is_err());
    assert!(ConfidenceSequence::new(1.0).is_err());
    assert!(ConfidenceSequence::new(f64::NAN).is_err());
    assert!(BettingEProcess::new(-0.1, TestDirection::GreaterThanNull, 0.05).is_err());
    assert!(BettingEProcess::new(1.1, TestDirection::LessThanNull, 0.05).is_err());

    let prog = compile_src("region A; state { loc: region = A; }");
    for bad in [
        SmcConfig { max_samples: 0, ..SmcConfig::default() },
        SmcConfig { max_steps: 0, ..SmcConfig::default() },
        SmcConfig { alpha: 0.0, ..SmcConfig::default() },
        SmcConfig { alpha: 1.0, ..SmcConfig::default() },
        SmcConfig { target_half_width: Some(0.5), ..SmcConfig::default() },
        SmcConfig { target_half_width: Some(0.0), ..SmcConfig::default() },
    ] {
        assert!(smc_program(&prog, bad, None, None, &[]).is_err());
    }
}
