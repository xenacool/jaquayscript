//! Severe verification suite for Issue #5:
//! Inline host skill checks (`<<check>>`, `<<white_check ... on expr>>`, `<<red_check ...>>`)
//! and White Check lock/reopen semantics inside Yarn Spinner choices.

use jaquay_checker::{CheckConfig, Verdict, check_program};
use jaquay_ir::{
    CheckLockState, TransitionLabel, compile_program, replay_trace, step_all_enabled,
};
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("parse ok");
    compile_program(&ast).expect("compile ok")
}

#[test]
fn white_check_locks_at_watermark_reopens_on_skill_increase_and_catches_exhausted_softlock() {
    // Spec 1: White check with NO fallback when logic caps out at 2 -> failing at wm 0, 1, AND 2
    // exhausts all retries and softlocks! `AlwaysWinnable` MUST catch this and replay cleanly!
    let softlock_src = r#"
        region Gate;
        state {
            loc: region = Gate;
            logic: int[0..2] = 0;
            gate_open: bool = false;
            attempts: int[0..4] = 0;
        }
        action StudyNotes() {
            requires logic < 2;
            modifies logic;
            logic += 1;
        }
        title: GuardPost
        location: Gate
        requires: !gate_open
        modifies: gate_open, attempts
        ---
        Guard: Papers, please.
        -> Persuade the guard <<white_check PersuadeGuard on logic>>
            <<pass>>
                <<set attempts +|= 1>>
                <<set gate_open = true>>
                Guard: Alright, go on through.
            <<fail>>
                <<set attempts +|= 1>>
                Guard: Nice try. Come back when you've thought this through.
            <<endcheck>>
        -> Step back
            Guard: Move along.
        ===
        no_softlock AlwaysWinnable: AG (!gate_open => EF gate_open);
        reachable CanReopenAndPass: gate_open && attempts >= 2;
    "#;
    let prog = compile(softlock_src);
    let rep = check_program(&prog, CheckConfig::default());

    let winnable = rep
        .properties
        .iter()
        .find(|p| p.name == "AlwaysWinnable")
        .unwrap();
    assert_eq!(
        winnable.verdict,
        Verdict::Fail,
        "exhausting all White Check watermarks (0, 1, 2) without fallback must fail AlwaysWinnable"
    );
    assert!(
        winnable.trace_replayed,
        "White Check exhaustion counterexample must replay cleanly: {winnable:#?}"
    );
    // Verify the trace actually contains `[PersuadeGuard::Fail]`!
    assert!(
        winnable
            .trace
            .iter()
            .any(|s| s.action.contains("PersuadeGuard::Fail")),
        "expected PersuadeGuard::Fail in trace: {:#?}",
        winnable.trace
    );

    // CanReopenAndPass MUST pass (fail at wm=0, study to logic=1, reopen, pass on attempt #2)!
    let reopen = rep
        .properties
        .iter()
        .find(|p| p.name == "CanReopenAndPass")
        .unwrap();
    assert_eq!(reopen.verdict, Verdict::Pass);
    assert!(reopen.trace_replayed);

    // Direct step-by-step operational verification of lock -> stay locked -> raise -> reopen -> pass:
    let s0 = prog.initial_state();
    let enter0 = step_all_enabled(&prog, &s0)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .expect("enter GuardPost");
    let fail_step = step_all_enabled(&prog, &enter0.next_state)
        .into_iter()
        .find(|s| {
            matches!(
                &s.label,
                TransitionLabel::ChooseDialogue { outcomes, .. }
                    if outcomes.iter().any(|o| o == "PersuadeGuard::Fail")
            )
        })
        .expect("PersuadeGuard::Fail outcome must exist");
    assert_eq!(
        fail_step.next_state.check_locks[0],
        CheckLockState::LockedAtWatermark(0)
    );

    // Re-enter GuardPost at logic=0: Persuade choice MUST be locked (absent from enabled steps)!
    let reenter_locked = step_all_enabled(&prog, &fail_step.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .expect("re-enter GuardPost");
    let locked_choices = step_all_enabled(&prog, &reenter_locked.next_state);
    assert!(
        !locked_choices.iter().any(|s| matches!(
            &s.label,
            TransitionLabel::ChooseDialogue { label, .. } if label.contains("Persuade")
        )),
        "White Check must remain locked while watermark (0) <= locked_watermark (0)"
    );

    // Now execute StudyNotes (logic: 0 -> 1) and re-enter GuardPost: Persuade MUST automatically reopen!
    let study = step_all_enabled(&prog, &fail_step.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::Action { action_id: 0, .. }))
        .expect("StudyNotes enabled");
    let reenter_open = step_all_enabled(&prog, &study.next_state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .expect("re-enter GuardPost after studying");
    let pass_step = step_all_enabled(&prog, &reenter_open.next_state)
        .into_iter()
        .find(|s| {
            matches!(
                &s.label,
                TransitionLabel::ChooseDialogue { outcomes, .. }
                    if outcomes.iter().any(|o| o == "PersuadeGuard::Pass")
            )
        })
        .expect("White Check must reopen and offer PersuadeGuard::Pass once logic > 0");
    assert_eq!(pass_step.next_state.check_locks[0], CheckLockState::Passed);

    // Full deterministic `replay_trace` across Fail -> Study -> Reopen -> Pass!
    let trace_labels = vec![
        enter0.label,
        fail_step.label,
        study.label,
        reenter_open.label,
        pass_step.label,
    ];
    let (replayed_state, viol) = replay_trace(&prog, &trace_labels).expect("replay ok");
    assert!(viol.is_none());
    assert_eq!(replayed_state, pass_step.next_state);
}

#[test]
fn red_check_one_shot_and_failure_forward_recovery_proves_always_winnable() {
    // 1. Red Check WITHOUT failure-forward recovery -> softlocks on Fail!
    let fragile_red = r#"
        region Docks;
        state {
            loc: region = Docks;
            has_ledger: bool = false;
            boss_mad: bool = false;
        }
        title: DockBoss
        location: Docks
        requires: !has_ledger
        modifies: has_ledger, boss_mad
        ---
        Boss: What do you want?
        -> Intimidate him <<red_check IntimidateBoss>>
            <<pass>>
                <<set has_ledger = true>>
                Boss: Take the ledger and leave!
            <<fail>>
                <<set boss_mad = true>>
                Boss: Get lost!
            <<endcheck>>
        -> Leave
            Boss: Good riddance.
        ===
        no_softlock AlwaysWinnable: AG (!has_ledger => EF has_ledger);
    "#;
    let p_fragile = compile(fragile_red);
    let r_fragile = check_program(&p_fragile, CheckConfig::default());
    assert_eq!(r_fragile.properties[0].verdict, Verdict::Fail);
    assert!(r_fragile.properties[0].trace_replayed);
    assert!(
        r_fragile.properties[0]
            .trace
            .iter()
            .any(|s| s.action.contains("IntimidateBoss::Fail"))
    );

    // 2. Red Check WITH failure-forward recovery + passive interjection + White Check with modifier!
    let resilient = r#"
        region Docks;
        state {
            loc: region = Docks;
            logic: int[0..1] = 0;
            found_clue: bool = false;
            has_ledger: bool = false;
            boss_mad: bool = false;
            saw_backdoor: bool = false;
        }
        action SearchAlley() {
            requires !found_clue;
            modifies found_clue;
            found_clue = true;
        }
        action SneakBackdoor() {
            requires saw_backdoor && !has_ledger;
            modifies has_ledger;
            has_ledger = true;
        }
        title: DockBoss
        location: Docks
        requires: !has_ledger
        modifies: has_ledger, boss_mad, saw_backdoor
        ---
        <<check SpotBackdoor>>
        <<pass>>
            Narrator: You notice an unlocked service hatch behind his desk.
            <<set saw_backdoor = true>>
        <<fail>>
            Narrator: The office looks sealed tight.
        <<endcheck>>
        Boss: Speak fast.
        -> Intimidate him <<red_check IntimidateBoss>>
            <<pass>>
                <<set has_ledger = true>>
            <<fail>>
                <<set boss_mad = true>>
                Narrator: He shoves you out—right past the unlocked side hatch!
                <<set saw_backdoor = true>>
            <<endcheck>>
        -> Reason with him
            <<check ReasonBoss white on logic + (if found_clue then 2 else 0)>>
            <<pass>>
                <<set has_ledger = true>>
            <<fail>>
                Boss: Bring me proof next time.
            <<endcheck>>
        -> Leave
            Boss: Fine.
        ===
        invariant LedgerImpliesDone: true;
        reachable WinViaRedPass: has_ledger && !boss_mad && !saw_backdoor;
        reachable WinViaFailureForward: has_ledger && boss_mad && saw_backdoor;
        no_softlock AlwaysWinnable: AG (!has_ledger => EF has_ledger);
    "#;
    let p_ok = compile(resilient);
    let r_ok = check_program(&p_ok, CheckConfig::default());
    assert!(r_ok.overall_pass, "failure-forward design should pass: {r_ok:#?}");
    assert!(
        r_ok.unreachable_choices.is_empty(),
        "all choices and inline check branches should be reachable, got: {:?}",
        r_ok.unreachable_choices
    );
}

#[test]
fn dead_branch_detection_flags_unreachable_inline_check_outcomes() {
    let src = r#"
        region Hub;
        state {
            loc: region = Hub;
            impossible: bool = false;
            done: bool = false;
        }
        title: Oracle
        location: Hub
        modifies: done
        ---
        Oracle: Ask.
        -> Secret test <<if impossible>> <<red_check UnreachableTest>>
            <<pass>>
                <<set done = true>>
            <<fail>>
                Oracle: Never seen.
            <<endcheck>>
        -> Normal exit
            <<set done = true>>
        ===
        reachable CanFinish: done;
    "#;
    let prog = compile(src);
    let rep = check_program(&prog, CheckConfig::default());
    assert!(rep.overall_pass);
    assert!(
        rep.unreachable_choices
            .iter()
            .any(|s| s.contains("UnreachableTest::Pass")),
        "expected dead-branch diagnostic for UnreachableTest::Pass, got {:?}",
        rep.unreachable_choices
    );
    assert!(
        rep.unreachable_choices
            .iter()
            .any(|s| s.contains("UnreachableTest::Fail")),
        "expected dead-branch diagnostic for UnreachableTest::Fail, got {:?}",
        rep.unreachable_choices
    );
}
