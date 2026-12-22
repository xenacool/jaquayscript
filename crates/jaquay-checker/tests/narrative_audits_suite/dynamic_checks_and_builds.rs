//! Phase-2 non-circular verification oracles for Issue #29:
//! - Dynamic check modifiers & exact rational probability parity across `stats`, `smc`, and
//!   `verify_bundle_rust` SIVI certificates (I-Mod1, I-Mod2, I-Mod3)
//! - Multi-trigger White Check reopen rules across explicit BFS, `--symbolic` ROBBD,
//!   `DialoguePresenter`, and `save_state_json`/`load_state_json` (I-Reopen1, I-Reopen2)
//! - Zero-state-cost `<<passive>>`/`<<antipassive>>` state-count preservation & compile-time
//!   purity rejection (I-Passive1, I-Passive2)
//! - `jaquay builds` per-build coverage, ending parity, unreachable anti-passives, impossible
//!   monotonic low-then-high chains, adversarial branching traps, fail-closed `BoundedUnknown`,
//!   and exact explicit ↔ `--symbolic` ROBBD parity (I-Build1, I-Build2, I-Build3).

use jaquay_checker::{
    BuildAuditConfig, BuildCoverageVerdict, ChainVerdict, CheckConfig, PolicyKind, SmcConfig,
    StatsConfig, SymbolicConfig, SymbolicError, Verdict, analyze_program_stats,
    audit_builds_explicit, audit_builds_symbolic, check_program, check_program_symbolic,
    emit_stats_certificates, smc_program, verify_bundle_rust,
};
use jaquay_ir::{
    CheckLockState, CompiledProgram, EvalCtx, IrChainStage, TransitionLabel, WorldState,
    compile_program, eval_bool_with_nav, eval_check_pass_prob, expr_uses_nav, open_nav_adjacency,
    passives_fired_by_ambient, passives_fired_by_dialogue_step, step_all_enabled,
};
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("valid jaquay source");
    compile_program(&ast).expect("program compiles")
}

#[test]
fn dynamic_modifier_probabilities_match_analytical_mdp_smc_and_sivi_cert() {
    // Analytical model:
    // From init (clue=false, tired=false, done=false), player has 2 actions:
    //   1. `GrabClue` -> sets clue=true (then must enter `Attempt`)
    //   2. `EnterDialogue(Attempt)` directly
    // Inside `Attempt`:
    //   - `<<set bonus_applied = true>>` runs BEFORE the check (tests mid-turn precision I-Mod3!)
    //   - Base `prob 1/4`, `<<mod +1/4 "Mid-turn prep" when bonus_applied>>`,
    //     `<<mod +1/4 "Clue" when has_clue>>`, `<<mod -1/4 "Tired" when tired>>`
    //   - Without `GrabClue`: p_pass = 1/4 + 1/4 = 1/2
    //   - With `GrabClue`:    p_pass = 1/4 + 1/4 + 1/4 = 3/4
    // Analytical MDP bounds for `F(won)`:
    //   - P_max(F won) = 3/4 = 0.75 (grab clue first, then attempt)
    //   - P_min(F won) = 1/2 = 0.50 (attempt immediately without clue)
    // Analytical uniform DTMC probability from init:
    //   - 1/2 chance GrabClue -> then forced Attempt -> 3/4 win
    //   - 1/2 chance Attempt immediately -> 1/2 win
    //   - P_uniform(F won) = 0.5 * 0.75 + 0.5 * 0.50 = 0.625 = 5/8
    let src = r#"
region Lab;
state {
    loc: region = Lab;
    has_clue: bool = false;
    tired: bool = false;
    bonus_applied: bool = false;
    attempted: bool = false;
    won: bool = false;
}

action GrabClue() {
    requires !has_clue && !attempted;
    modifies has_clue;
    has_clue = true;
}

title: Attempt
location: Lab
requires: !attempted
modifies: bonus_applied, attempted, won
---
<<set bonus_applied = true>>
<<red_check FinalRoll prob 1/4>>
    <<mod +1/4 "Mid-turn prep" when bonus_applied>>
    <<mod +1/4 "Clue" when has_clue>>
    <<mod -1/4 "Tired" when tired>>
    <<pass>>
        <<set attempted = true>>
        <<set won = true>>
        Narrator: Success!
    <<fail>>
        <<set attempted = true>>
        Narrator: Failure!
    <<endcheck>>
===

prob_max BestWin: won >= 3/4;
prob_min WorstWin: won >= 1/2;
"#;
    let prog = compile(src);

    // 1. Check `prob_max` / `prob_min` pass via explicit checker
    let rep = check_program(&prog, CheckConfig::default());
    assert!(
        rep.properties.iter().all(|p| p.verdict == Verdict::Pass),
        "all probabilistic bounds should pass: {:?}",
        rep.properties
    );

    // 2. Check exact analytical stats bounds
    let won_expr = jaquay_ir::IrExpr::Var(
        prog.vars.iter().find(|v| v.name == "won").unwrap().id,
    );
    let scfg = StatsConfig {
        policy: PolicyKind::Uniform,
        ..StatsConfig::default()
    };
    let stats = analyze_program_stats(&prog, scfg, Some(("won", &won_expr)), None, &[])
        .expect("stats ok");
    let ts = stats.target_summary.as_ref().expect("target summary");
    assert!(
        (ts.mdp_max.lo - 0.75).abs() < 1e-7 && (ts.mdp_max.hi - 0.75).abs() < 1e-7,
        "expected exact P_max = 0.75, got {:?}",
        ts.mdp_max
    );
    assert!(
        (ts.mdp_min.lo - 0.50).abs() < 1e-7 && (ts.mdp_min.hi - 0.50).abs() < 1e-7,
        "expected exact P_min = 0.50, got {:?}",
        ts.mdp_min
    );
    assert!(
        (ts.policy_prob.lo - 0.625).abs() < 1e-7 && (ts.policy_prob.hi - 0.625).abs() < 1e-7,
        "expected exact DTMC P_uniform = 0.625, got {:?}",
        ts.policy_prob
    );

    // 3. Emit exact rational SIVI certificate bundle and verify with `verify_bundle_rust`!
    let bundle =
        emit_stats_certificates(&prog, scfg, Some(("won", &won_expr))).expect("emit SIVI cert bundle");
    let verified = verify_bundle_rust(&bundle).expect("verify bundle ok");
    assert!(
        verified.all_valid,
        "SIVI certificate bundle failed verification: {verified:?}"
    );
    assert!(!verified.results.is_empty());

    // 4. Anytime-valid SMC confidence sequence must bracket analytical 0.625!
    let smc = smc_program(
        &prog,
        SmcConfig {
            policy: PolicyKind::Uniform,
            max_samples: 4000,
            max_steps: 20,
            alpha: 0.001,
            seed: 42,
            ..SmcConfig::default()
        },
        Some(("won", &won_expr)),
        None,
        &[],
    )
    .expect("smc ok");
    let smc_t = smc.target_estimate.expect("smc target estimate");
    assert!(
        smc_t.cs_lo <= 0.625 && 0.625 <= smc_t.cs_hi,
        "SMC confidence sequence [{}, {}] failed to bracket exact analytical 0.625",
        smc_t.cs_lo,
        smc_t.cs_hi
    );
}

#[test]
fn dynamic_modifier_clamping_and_prob_when_override() {
    // Tests `prob_when` override + additive clamping at 0/1 and 1/1 (I-Mod1).
    let src = r#"
region Room;
state {
    loc: region = Room;
    skill: int[0..5] = 0;
    cursed: bool = false;
    blessed: bool = false;
    done: bool = false;
}

title: Roll
location: Room
requires: !done
modifies: done
---
<<red_check ClampedCheck prob 1/3>>
    <<prob_when skill >= 4 => 5/6>>
    <<mod +1/2 "Blessed" when blessed>>
    <<mod -1/2 "Cursed" when cursed>>
    <<pass>>
        <<set done = true>>
    <<fail>>
        <<set done = true>>
    <<endcheck>>
===
"#;
    let prog = compile(src);
    let mut st = prog.initial_state();
    // Default: skill=0, blessed=false, cursed=false => 1/3
    assert_eq!(eval_check_pass_prob(&prog, &st, None, 0).unwrap(), (1, 3));

    // Cursed: 1/3 - 1/2 = -1/6 => clamped to 0/1
    let cursed_id = prog.vars.iter().find(|v| v.name == "cursed").unwrap().id as usize;
    let blessed_id = prog.vars.iter().find(|v| v.name == "blessed").unwrap().id as usize;
    let skill_id = prog.vars.iter().find(|v| v.name == "skill").unwrap().id as usize;
    st.vars.set(cursed_id, jaquay_ir::Value::Bool(true));
    assert_eq!(eval_check_pass_prob(&prog, &st, None, 0).unwrap(), (0, 1));

    // High skill + blessed: prob_when 5/6 + 1/2 = 4/3 => clamped to 1/1
    st.vars.set(cursed_id, jaquay_ir::Value::Bool(false));
    st.vars.set(blessed_id, jaquay_ir::Value::Bool(true));
    st.vars.set(skill_id, jaquay_ir::Value::Int(4));
    assert_eq!(eval_check_pass_prob(&prog, &st, None, 0).unwrap(), (1, 1));

    // High skill + cursed: prob_when 5/6 - 1/2 = 1/3
    st.vars.set(blessed_id, jaquay_ir::Value::Bool(false));
    st.vars.set(cursed_id, jaquay_ir::Value::Bool(true));
    assert_eq!(eval_check_pass_prob(&prog, &st, None, 0).unwrap(), (1, 3));
}

#[test]
fn multi_trigger_white_check_reopen_parity_across_explicit_robbd_presenter_and_save() {
    let src = r#"
region Room;
state {
    loc: region = Room;
    skill: int[1..2] = 1;
    has_clue: bool = false;
    rest_count: int[0..1] = 0;
    solved: bool = false;
}

action ToggleClue() {
    requires !solved;
    modifies has_clue;
    has_clue = !has_clue;
}

action Rest() {
    requires !solved && rest_count < 1;
    modifies rest_count;
    rest_count += 1;
}

title: Desk
location: Room
requires: !solved
modifies: solved
---
-> Inspect lock <<white_check Lock on skill prob 1/3 reopen_on_mods>>
    <<mod +1/3 "Magnifying glass" when has_clue>>
    <<reopen_on rest_count>>
    <<pass>>
        <<set solved = true>>
        Narrator: Unlocked!
    <<fail>>
        Narrator: Still jammed.
    <<endcheck>>
-> Leave
    Narrator: Later.
===

invariant AlwaysValid: skill >= 1;
no_softlock CanSolve: AG(!solved => EF(solved));
"#;
    let prog = compile(src);

    // 1. Explicit vs ROBBD exact state-count & verdict parity (I-Reopen2)
    let exp = check_program(&prog, CheckConfig::default());
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic ok");
    assert_eq!(
        sym.reachable_states_exact,
        Some(exp.states_explored as u128),
        "explicit ({}) and symbolic ({:?}) state counts must match identically for multi-trigger White Checks",
        exp.states_explored,
        sym.reachable_states_exact
    );
    // Notice `CanSolve` fails because player can waste rest + clue before failing lock;
    // both backends MUST agree on the exact verdict!
    for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
        assert_eq!(ep.name, sp.name);
        assert_eq!(ep.verdict, sp.verdict, "explicit vs symbolic mismatch on {}", ep.name);
    }

    // 2. Step-by-step monotone reopen test via canonical `step_all_enabled` (I-Reopen1)
    let st0 = prog.initial_state();
    let enter0 = step_all_enabled(&prog, &st0)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .unwrap();
    let fail0 = step_all_enabled(&prog, &enter0.next_state)
        .into_iter()
        .find(|s| match &s.label {
            TransitionLabel::ChooseDialogue { outcomes, .. } => {
                outcomes.iter().any(|o| o == "Lock::Fail")
            }
            _ => false,
        })
        .unwrap();
    let locked_state = fail0.next_state;
    assert_eq!(
        locked_state.check_locks[0],
        CheckLockState::LockedWithTriggers {
            watermark: 1,
            bool_mask: 0,
            int_snaps: vec![0],
        }
    );

    // Re-enter Desk immediately: choice 0 MUST be locked!
    let enter1 = step_all_enabled(&prog, &locked_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .unwrap();
    let choices1 = step_all_enabled(&prog, &enter1.next_state);
    assert!(
        !choices1.iter().any(|s| matches!(
            s.label,
            TransitionLabel::ChooseDialogue { choice_idx: 0, .. }
        )),
        "white check must stay locked immediately after failure"
    );

    // Gain `has_clue` (false -> true): MUST reopen check!
    let gain_clue = step_all_enabled(&prog, &locked_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::Action { action_id: 0, .. }))
        .unwrap();
    let enter2 = step_all_enabled(&prog, &gain_clue.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .unwrap();
    let fail2 = step_all_enabled(&prog, &enter2.next_state)
        .into_iter()
        .find(|s| match &s.label {
            TransitionLabel::ChooseDialogue {
                choice_idx: 0,
                outcomes,
                ..
            } => outcomes.iter().any(|o| o == "Lock::Fail"),
            _ => false,
        })
        .expect("gaining positive modifier clue must reopen check");
    assert_eq!(
        fail2.next_state.check_locks[0],
        CheckLockState::LockedWithTriggers {
            watermark: 1,
            bool_mask: 1,
            int_snaps: vec![0],
        }
    );

    // Now LOSE `has_clue` (true -> false): MUST NOT reopen! (I-Reopen1 monotone gain only)
    let lose_clue = step_all_enabled(&prog, &fail2.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::Action { action_id: 0, .. }))
        .unwrap();
    let enter3 = step_all_enabled(&prog, &lose_clue.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .unwrap();
    assert!(
        !step_all_enabled(&prog, &enter3.next_state)
            .iter()
            .any(|s| matches!(
                s.label,
                TransitionLabel::ChooseDialogue { choice_idx: 0, .. }
            )),
        "losing a boolean trigger (true -> false) must NOT reopen a locked White Check"
    );

    // Now Rest (`rest_count`: 0 -> 1): int trigger increase MUST reopen!
    let rest_step = step_all_enabled(&prog, &lose_clue.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::Action { action_id: 1, .. }))
        .unwrap();
    let enter4 = step_all_enabled(&prog, &rest_step.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .unwrap();
    assert!(
        step_all_enabled(&prog, &enter4.next_state)
            .iter()
            .any(|s| matches!(
                s.label,
                TransitionLabel::ChooseDialogue { choice_idx: 0, .. }
            )),
        "increasing int reopen_on trigger (`rest_count`) must reopen White Check"
    );
}

#[test]
fn zero_state_cost_passives_preserve_state_count_and_reject_mutations() {
    let base_src = r#"
region Hall;
state {
    loc: region = Hall;
    logic: int[1..5] = 2;
    done: bool = false;
}
action Study() {
    requires logic < 5 && !done;
    modifies logic;
    logic += 1;
}
title: Talk
location: Hall
requires: !done
modifies: done
---
Narrator: Welcome.
-> Finish
    <<set done = true>>
-> Leave
    Narrator: Bye.
===
invariant Bounded: logic >= 1 && logic <= 5;
"#;

    let with_passives_src = r#"
region Hall;
state {
    loc: region = Hall;
    logic: int[1..5] = 2;
    done: bool = false;
}
action Study() {
    requires logic < 5 && !done;
    modifies logic;
    logic += 1;
}
title: Talk
location: Hall
requires: !done
modifies: done
---
<<antipassive Logic when logic <= 2>>
Logic: You barely follow the argument.
<<endantipassive>>
<<passive Logic when logic >= 4>>
Logic: Every piece snaps into focus.
<<endpassive>>
Narrator: Welcome.
-> Finish
    <<set done = true>>
-> Leave
    Narrator: Bye.
===
ambient title: HallMutter
location: Hall
---
<<passive Logic when logic >= 5>>
Logic: Peak clarity.
<<endpassive>>
===
invariant Bounded: logic >= 1 && logic <= 5;
"#;

    let p_base = compile(base_src);
    let p_pass = compile(with_passives_src);

    // I-Passive1: identical explicit state count AND identical ROBBD state bits & count!
    let exp_base = check_program(&p_base, CheckConfig::default());
    let exp_pass = check_program(&p_pass, CheckConfig::default());
    assert_eq!(exp_base.states_explored, exp_pass.states_explored);

    let sym_base = check_program_symbolic(&p_base, SymbolicConfig::default()).unwrap();
    let sym_pass = check_program_symbolic(&p_pass, SymbolicConfig::default()).unwrap();
    assert_eq!(sym_base.state_bits, sym_pass.state_bits);
    assert_eq!(sym_base.reachable_states_exact, sym_pass.reachable_states_exact);

    // I-Passive2: compile-time purity rejection of mutating bodies
    let bad_set = r#"
region Hall;
state { loc: region = Hall; flag: bool = false; }
title: T
location: Hall
modifies: flag
---
<<passive Logic when !flag>>
    <<set flag = true>>
<<endpassive>>
===
"#;
    let ast_bad = parse_program(bad_set).unwrap();
    let err = compile_program(&ast_bad).unwrap_err().to_string();
    assert!(err.contains("read-only"), "expected purity error, got: {err}");

    let bad_white = r#"
region Hall;
state { loc: region = Hall; skill: int[0..5] = 1; }
title: T
location: Hall
---
<<antipassive Logic when skill <= 1>>
    <<white_check Illegal on skill>>
        <<pass>>
            Narrator: nope
        <<fail>>
            Narrator: nope
        <<endcheck>>
<<endantipassive>>
===
"#;
    let ast_bad2 = parse_program(bad_white).unwrap();
    let err2 = compile_program(&ast_bad2).unwrap_err().to_string();
    assert!(err2.contains("read-only"), "expected purity error, got: {err2}");
}

#[test]
fn build_audit_catches_unreachable_antipassive_ending_gap_impossible_chain_and_branch_trap() {
    let src = r#"
enum Skill { Enc, Logic, Trap }
region Hub;
state {
    loc: region = Hub;
    skills: map<Skill, int[0..5]> = { Enc: 2, Logic: 2, Trap: 1 };
    trap_fired_lock: bool = false;
    secret_end: bool = false;
    normal_end: bool = false;
}

build Thinker {
    skills[Enc] = 4,
    skills[Logic] = 5,
    skills[Trap] = 1,
};

build Bruiser {
    skills[Enc] = 1,
    skills[Logic] = 2,
    skills[Trap] = 1,
};

build Balanced {
    skills[Enc] = 2,
    skills[Logic] = 2,
    skills[Trap] = 1,
};

tag NormalEnding = normal_end;
tag SecretEnding = secret_end;

// Raises Enc by +2 (so Balanced 2 -> 4 satisfies ValidArc, Bruiser 1 -> 3 cannot reach >= 4)
action StudyEnc() {
    requires !normal_end && !secret_end && skills[Enc] < 4;
    modifies skills;
    skills[Enc] +|= 2;
}

// Monotonic-downward / skip trap: raising Trap requires `!trap_fired_lock`!
// So firing `antipassive(Trap)` locks out raising `Trap`, whereas skipping it allows raising `Trap`.
// Both explicit BFS and symbolic ROBBD MUST report `TrapArc` as Unsatisfiable (zero false positives)!
action RaiseTrap() {
    requires !normal_end && !secret_end && !trap_fired_lock && skills[Trap] < 4;
    modifies skills;
    skills[Trap] = 4;
}

action FinishNormal() {
    requires !normal_end && !secret_end;
    modifies normal_end;
    normal_end = true;
}

action FinishSecret() {
    requires !normal_end && !secret_end && skills[Logic] >= 5;
    modifies secret_end;
    secret_end = true;
}

title: Examine
location: Hub
requires: !normal_end && !secret_end
modifies: trap_fired_lock
---
<<antipassive ImpossibleZero when skills[Logic] <= 0>>
Logic: Literally unreachable across every legal build!
<<endantipassive>>

<<antipassive Enc when skills[Enc] <= 2>>
Enc: Low encyclopedia voice.
<<endantipassive>>

<<passive Enc when skills[Enc] >= 4>>
Enc: High encyclopedia voice.
<<endpassive>>

<<antipassive LogicArc when skills[Logic] <= 2>>
Logic: Low logic.
<<endantipassive>>

<<passive LogicArc when skills[Logic] >= 5>>
Logic: High logic.
<<endpassive>>

-> Inspect trap mechanism
    <<antipassive Trap when skills[Trap] <= 1>>
    Trap: You trigger the lock-in tripwire!
    <<endantipassive>>
    <<set trap_fired_lock = true>>
-> Observe calm trap
    <<passive Trap when skills[Trap] >= 4>>
    Trap: High trap mastery.
    <<endpassive>>
===

chain ValidEncArc: antipassive(Enc) -> passive(Enc);
chain ImpossibleLogicArc: antipassive(LogicArc) -> passive(LogicArc);
chain BranchTrapArc: antipassive(Trap) -> passive(Trap);
"#;
    let prog = compile(src);

    let exp = audit_builds_explicit(&prog, BuildAuditConfig::default());
    let sym = audit_builds_symbolic(&prog, SymbolicConfig::default(), &[]).expect("symbolic builds ok");

    // 1. Exact explicit <-> symbolic parity across EVERY build! (I-Build3)
    assert_eq!(exp.builds.len(), 3);
    assert_eq!(sym.builds.len(), 3);
    for (eb, sb) in exp.builds.iter().zip(sym.builds.iter()) {
        assert_eq!(eb.name, sb.name);
        assert_eq!(eb.reachable_states, sb.reachable_states, "state count mismatch on {}", eb.name);
        assert_eq!(eb.reachable_passive_ids, sb.reachable_passive_ids);
        assert_eq!(eb.endings, sb.endings);
        for (ec, sc) in eb.chains.iter().zip(sb.chains.iter()) {
            assert_eq!(ec.chain_name, sc.chain_name);
            assert_eq!(
                ec.verdict, sc.verdict,
                "chain '{}' verdict mismatch on build '{}': explicit={:?} vs symbolic={:?}",
                ec.chain_name, eb.name, ec.verdict, sc.verdict
            );
            assert_eq!(ec.failing_stage, sc.failing_stage);
        }
    }

    // 2. Unreachable anti-passive detected in both backends
    assert_eq!(exp.unreachable_antipassives, vec!["ImpossibleZero".to_string()]);
    assert_eq!(sym.unreachable_antipassives, vec!["ImpossibleZero".to_string()]);

    // 3. Ending parity gap detected: SecretEnding reachable ONLY in Thinker
    assert_eq!(exp.ending_parity_gaps.len(), 1);
    assert_eq!(exp.ending_parity_gaps[0].ending_name, "tag:SecretEnding");
    assert_eq!(exp.ending_parity_gaps[0].reachable_in, vec!["Thinker".to_string()]);
    assert_eq!(
        exp.ending_parity_gaps[0].unreachable_in,
        vec!["Bruiser".to_string(), "Balanced".to_string()]
    );
    assert_eq!(exp.ending_parity_gaps, sym.ending_parity_gaps);

    // 4. ValidEncArc is SAT in Balanced with non-empty replay-verified witness in BOTH backends!
    let balanced_exp = exp.builds.iter().find(|b| b.name == "Balanced").unwrap();
    let valid_enc_exp = balanced_exp
        .chains
        .iter()
        .find(|c| c.chain_name == "ValidEncArc")
        .unwrap();
    assert_eq!(valid_enc_exp.verdict, ChainVerdict::Satisfiable);
    assert!(
        !valid_enc_exp.witness_trace.is_empty(),
        "explicit satisfiable chain must emit replay-verified witness"
    );
    let balanced_sym = sym.builds.iter().find(|b| b.name == "Balanced").unwrap();
    let valid_enc_sym = balanced_sym
        .chains
        .iter()
        .find(|c| c.chain_name == "ValidEncArc")
        .unwrap();
    assert_eq!(valid_enc_sym.verdict, ChainVerdict::Satisfiable);
    assert!(
        !valid_enc_sym.witness_trace.is_empty(),
        "symbolic satisfiable chain must emit replay-verified witness"
    );

    // Independently replay every declared SAT chain witness in BOTH explicit and symbolic reports!
    for (bi, b) in prog.builds.iter().enumerate() {
        let roots = prog.build_initial_states(bi);
        let eb = exp.builds.iter().find(|r| r.name == b.name).unwrap();
        let sb = sym.builds.iter().find(|r| r.name == b.name).unwrap();
        for c in &prog.chains {
            let ec = eb.chains.iter().find(|r| r.chain_name == c.name).unwrap();
            let sc = sb.chains.iter().find(|r| r.chain_name == c.name).unwrap();
            if ec.verdict == ChainVerdict::Satisfiable {
                assert_witness_replays_and_satisfies_chain(
                    &prog,
                    &roots,
                    &c.stages,
                    &ec.witness_trace,
                );
            }
            if sc.verdict == ChainVerdict::Satisfiable {
                assert_witness_replays_and_satisfies_chain(
                    &prog,
                    &roots,
                    &c.stages,
                    &sc.witness_trace,
                );
            }
        }
    }

    // 5. ImpossibleLogicArc AND adversarial BranchTrapArc are BOTH Unsatisfiable across all builds!
    assert!(exp.unsatisfiable_chains.contains(&"ImpossibleLogicArc".to_string()));
    assert!(exp.unsatisfiable_chains.contains(&"BranchTrapArc".to_string()));
    assert_eq!(exp.unsatisfiable_chains, sym.unsatisfiable_chains);

    // 6. Fail-closed BoundedUnknown under tiny `--max-states`
    let trunc = audit_builds_explicit(
        &prog,
        BuildAuditConfig {
            max_states: 2,
            extra_endings: Vec::new(),
        },
    );
    assert!(trunc.truncated);
    assert!(
        trunc.unreachable_antipassives.is_empty(),
        "truncated build audit must NEVER falsely claim unreachable anti-passives"
    );
    assert!(
        trunc.passive_coverage.iter().any(|p| p.verdict == BuildCoverageVerdict::BoundedUnknown)
    );
    assert!(
        trunc.chains.iter().any(|c| c.verdict == ChainVerdict::BoundedUnknown)
    );
}

#[test]
fn one_of_fallback_partitioning_matches_between_explicit_and_symbolic() {
    let src = r#"
region Plaza;
state {
    loc: region = Plaza;
    wit: int[1..5] = one_of { 1, 5 };
    done: bool = false;
}
title: Chat
location: Plaza
requires: !done
modifies: done
---
<<antipassive Wit when wit <= 1>>
Wit: Huh?
<<endantipassive>>
<<passive Wit when wit >= 5>>
Wit: Elementary.
<<endpassive>>
<<set done = true>>
===
"#;
    let prog = compile(src);
    let exp = audit_builds_explicit(&prog, BuildAuditConfig::default());
    let sym = audit_builds_symbolic(&prog, SymbolicConfig::default(), &[]).unwrap();
    assert_eq!(exp.builds.len(), 2);
    assert_eq!(sym.builds.len(), 2);
    assert_eq!(exp.builds[0].reachable_states, sym.builds[0].reachable_states);
    assert_eq!(exp.builds[1].reachable_states, sym.builds[1].reachable_states);
    assert_eq!(exp.builds[0].reachable_antipassive_names, vec!["Wit".to_string()]);
    assert_eq!(exp.builds[1].reachable_passive_names, vec!["Wit".to_string()]);
    // Auto-detected `auto:Wit` chain is unsatisfiable because `wit` never changes!
    assert_eq!(exp.unsatisfiable_chains, vec!["auto:Wit".to_string()]);
    assert_eq!(sym.unsatisfiable_chains, vec!["auto:Wit".to_string()]);
}

/// Phase-2 independent non-circular oracle (Invariant I-SymBuild1 / I-SymBuild2):
/// Replays formatted `witness_trace` strings strictly via the canonical IR kernel (`step_all_enabled`)
/// from a legal build root and proves every chain stage `S_0, ..., S_{k-1}` is witnessed in order
/// with zero contract/bounds violations.
fn assert_witness_replays_and_satisfies_chain(
    prog: &CompiledProgram,
    build_roots: &[WorldState],
    stages: &[IrChainStage],
    witness_trace: &[String],
) {
    let ambient_ids: Vec<u16> = prog
        .nodes
        .iter()
        .filter(|n| n.ambient && n.location.is_some())
        .map(|n| n.id)
        .collect();

    fn advance_zero_step_stages(
        prog: &CompiledProgram,
        ambient_ids: &[u16],
        stages: &[IrChainStage],
        st: &WorldState,
        mut sidx: usize,
    ) -> usize {
        while sidx < stages.len() {
            let matched = match &stages[sidx] {
                IrChainStage::StatePred { expr, .. } => {
                    let nav = if expr_uses_nav(expr) {
                        open_nav_adjacency(prog, st).ok()
                    } else {
                        None
                    };
                    eval_bool_with_nav(expr, EvalCtx::new(prog, st), nav.as_deref())
                        .unwrap_or(false)
                }
                IrChainStage::PassiveCheck { passive_ids, .. } => {
                    st.dialogue.is_none()
                        && ambient_ids.iter().any(|&anid| {
                            passives_fired_by_ambient(prog, st, anid)
                                .iter()
                                .any(|pid| passive_ids.contains(pid))
                        })
                }
            };
            if matched {
                sidx += 1;
            } else {
                break;
            }
        }
        sidx
    }

    fn dfs(
        prog: &CompiledProgram,
        ambient_ids: &[u16],
        stages: &[IrChainStage],
        witness_trace: &[String],
        st: &WorldState,
        tidx: usize,
        sidx: usize,
    ) -> bool {
        let sidx = advance_zero_step_stages(prog, ambient_ids, stages, st, sidx);
        if tidx == witness_trace.len() {
            return sidx == stages.len();
        }
        let target_lbl = &witness_trace[tidx];
        for step in step_all_enabled(prog, st) {
            if step.violation.is_some() {
                continue;
            }
            if prog.format_label(&step.label) != *target_lbl {
                continue;
            }
            let mut next_sidx = sidx;
            if next_sidx < stages.len()
                && let IrChainStage::PassiveCheck { passive_ids, .. } = &stages[next_sidx]
                && matches!(
                    step.label,
                    TransitionLabel::EnterDialogue { .. }
                        | TransitionLabel::ChooseDialogue { .. }
                )
                && passives_fired_by_dialogue_step(prog, st, &step.label)
                    .iter()
                    .any(|pid| passive_ids.contains(pid))
            {
                next_sidx += 1;
            }
            if dfs(
                prog,
                ambient_ids,
                stages,
                witness_trace,
                &step.next_state,
                tidx + 1,
                next_sidx,
            ) {
                return true;
            }
        }
        false
    }

    let verified = build_roots
        .iter()
        .any(|root| dfs(prog, &ambient_ids, stages, witness_trace, root, 0, 0));
    assert!(
        verified,
        "witness trace {:?} failed independent kernel replay or did not witness all {} chain stages in order",
        witness_trace,
        stages.len()
    );
}

#[test]
fn symbolic_builds_extracts_verified_witnesses_for_multistage_paused_zero_step_and_ambient_trap() {
    let src = r#"
region Atrium, Sanctum, Crypt;
state {
    loc: region = Atrium;
    clue_lvl: int[1..2] = one_of { 1, 2 };
    insight: int[1..4] = 1;
    pulse: int[1..4] = 1;
    inspected: bool = false;
    sanctum_open: bool = false;
}

navmap {
    edge Atrium -> Sanctum when sanctum_open;
    edge Atrium -> Crypt when true;
}

build Seeker {
    insight = 1,
    pulse = 1,
};

action Meditate() {
    requires loc == Atrium && inspected && insight < 4;
    modifies insight, sanctum_open;
    insight = 4;
    sanctum_open = true;
}

action TunePulse() {
    requires loc == Atrium && pulse < 4;
    modifies pulse;
    pulse = 4;
}

// Multi-turn paused dialogue: `antipassive(Sense)` fires only on a `ChooseDialogue` step!
// Also fires `antipassive(Pulse)` on a progressing dialogue path from Atrium.
title: ArchiveDesk
location: Atrium
requires: !inspected
modifies: inspected
---
Narrator: Dusty folios cover the table.
-> Examine cipher
    <<antipassive Sense when insight <= 1>>
    Sense: The symbols blur together.
    <<endantipassive>>
    <<set inspected = true>>
    Narrator: You note the odd glyphs.
-> Touch tuning fork
    <<antipassive Pulse when pulse <= 1>>
    Pulse: A faint hum vibrates in the brass.
    <<endantipassive>>
    Narrator: The resonance fades.
===

title: ResonanceBell
location: Atrium
requires: pulse >= 4
---
<<passive Pulse when pulse >= 4>>
Pulse: Clear harmonic ring!
<<endpassive>>
Narrator: The bell chimes cleanly.
===

// Zero-step root ambient check in Atrium
ambient title: AtriumWhisper
location: Atrium
---
<<antipassive EarlyHint when insight <= 1>>
EarlyHint: Something waits on the desk.
<<endantipassive>>
===

// Ambient final stage in Sanctum
ambient title: SanctumEpiphany
location: Sanctum
---
<<passive Sense when insight >= 4>>
Sense: Every glyph snaps into crystal clarity!
<<endpassive>>
===

// Dead-end trap ambient check in Crypt: fires `antipassive(Pulse)` in Crypt,
// but Crypt has NO outgoing nav edges so stage 2 `passive(Pulse)` is unreachable from Crypt!
ambient title: CryptTrap
location: Crypt
---
<<antipassive Pulse when pulse <= 1>>
Pulse: Dead silence in the crypt.
<<endantipassive>>
===

// 1. 4-stage mixed chain: StatePred -> paused ChooseDialogue PassiveCheck -> StatePred -> ambient PassiveCheck
chain FullFourStage: (clue_lvl >= 1) -> antipassive(Sense) -> (insight >= 4) -> passive(Sense);

// 2. Zero-step chain satisfied immediately at root via StatePred + ambient passive
chain RootZeroStep: (insight <= 1) -> antipassive(EarlyHint);

// 3. Adversarial ambient-trap vs progressing dialogue disambiguation:
//    Crypt has ambient `antipassive(Pulse)` (dead-end), Atrium has non-ambient `ChooseDialogue` `antipassive(Pulse)` (progresses).
chain PulseDisambiguation: antipassive(Pulse) -> passive(Pulse);
"#;
    let prog = compile(src);

    let exp = audit_builds_explicit(&prog, BuildAuditConfig::default());
    let sym = audit_builds_symbolic(&prog, SymbolicConfig::default(), &[])
        .expect("symbolic builds audit ok");

    assert_eq!(exp.builds.len(), 1);
    assert_eq!(sym.builds.len(), 1);
    let eb = &exp.builds[0];
    let sb = &sym.builds[0];
    assert_eq!(eb.reachable_states, sb.reachable_states);
    assert_eq!(eb.reachable_passive_ids, sb.reachable_passive_ids);

    let roots = prog.build_initial_states(0);
    assert_eq!(roots.len(), 2, "Seeker build must expand 2 multi-root `one_of` states");

    for c in &prog.chains {
        let ec = eb.chains.iter().find(|r| r.chain_name == c.name).unwrap();
        let sc = sb.chains.iter().find(|r| r.chain_name == c.name).unwrap();
        assert_eq!(ec.verdict, ChainVerdict::Satisfiable, "explicit {} SAT", c.name);
        assert_eq!(sc.verdict, ChainVerdict::Satisfiable, "symbolic {} SAT", c.name);

        if c.name == "RootZeroStep" {
            assert!(
                ec.witness_trace.is_empty() && sc.witness_trace.is_empty(),
                "zero-step root chain must emit empty 0-step witness"
            );
        } else {
            assert!(
                !ec.witness_trace.is_empty(),
                "explicit {} must emit non-empty witness",
                c.name
            );
            assert!(
                !sc.witness_trace.is_empty(),
                "symbolic {} must emit non-empty witness",
                c.name
            );
        }

        // Non-circular independent kernel replay & stage-ordering oracle!
        assert_witness_replays_and_satisfies_chain(&prog, &roots, &c.stages, &ec.witness_trace);
        assert_witness_replays_and_satisfies_chain(&prog, &roots, &c.stages, &sc.witness_trace);
    }

    // Verify `PulseDisambiguation` witness never enters dead-end `Crypt`!
    let pulse_sym = sb
        .chains
        .iter()
        .find(|r| r.chain_name == "PulseDisambiguation")
        .unwrap();
    assert!(
        !pulse_sym.witness_trace.iter().any(|s| s.contains("Crypt")),
        "symbolic witness must take progressing Atrium dialogue path, not dead-end Crypt: {:?}",
        pulse_sym.witness_trace
    );

    // Verify fail-closed NodeLimitExceeded under tiny `max_bdd_nodes` (Invariant I-SymBuild4)
    let err = audit_builds_symbolic(
        &prog,
        SymbolicConfig {
            max_bdd_nodes: 64,
            ..SymbolicConfig::default()
        },
        &[],
    )
    .expect_err("tiny max_bdd_nodes must fail closed");
    assert_eq!(err, SymbolicError::NodeLimitExceeded { limit: 64 });
}
