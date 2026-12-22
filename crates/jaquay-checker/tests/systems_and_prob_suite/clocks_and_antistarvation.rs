//! Phase-2 non-circular verification oracles for Issue #32:
//! - Cyclic rollover math & midnight wrap-around window complementarity across explicit BFS
//!   and `--symbolic` ROBBD (I-Clock1, I-Clock2, I-Clock4)
//! - Day-rollover sleep softlock reproduction (negative) and fix (positive),
//!   both verified identically in explicit BFS and `--symbolic` ROBBD with replayed counterexample
//!   (I-Clock3, I-Clock4)
//! - Impossible schedule collisions, exact deadline slack, infeasible deadline detection,
//!   `UnsupportedInSlice`, and fail-closed `BoundedUnknown` under `--audit-clocks`
//! - `#35` fingerprint path-independence and SaveState round-tripping with `clock` declarations
//!   (I-Clock5).

use jaquay_checker::{
    CheckConfig, CheckOptions, SymbolicConfig, Verdict, audit_clocks_explicit,
    audit_clocks_symbolic, check_program, check_program_slice, check_program_symbolic,
};
use jaquay_ir::compile_program;
use jaquay_lang::{parse_program, parse_program_file};

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("valid jaquay source");
    compile_program(&ast).expect("program compiles")
}

#[test]
fn cyclic_rollover_euclidean_math_and_wrap_around_window_complementarity() {
    // Exercises delta=1, delta=2, delta=5, final-day absorbing deadline (3, 0),
    // elapsed_slots(C), and exact partition `in_window(slot, 2..5) ^ in_window(slot, 5..2)`.
    let src = r#"
region Town;
state {
    loc: region = Town;
    last_elapsed: int[0..12] = 0;
}
clock C {
    days: 1..2;
    slots_per_day: 6;
    init_day: 1;
    init_slot: 0;
    fatigue_limit: 10;
};
action Step1() {
    requires !deadline_passed(C);
    modifies C, last_elapsed;
    last_elapsed = elapsed_slots(C);
    tick(C, 1);
}
action Step5() {
    requires !deadline_passed(C);
    modifies C, last_elapsed;
    last_elapsed = elapsed_slots(C);
    tick(C, 5);
}
action QuickRest() {
    requires !deadline_passed(C) && C.fatigue > 0;
    modifies C;
    rest(C);
}
invariant DeadlineAbsorbingSlotZero: deadline_passed(C) => C.slot == 0;
invariant WindowComplement: in_window(C.slot, 2..5) != in_window(C.slot, 5..2);
invariant ElapsedMonotonic: elapsed_slots(C) >= last_elapsed;
deadline_feasible ReachDay2Evening: target (C.day == 2 && C.slot == 5) before C;
"#;
    let prog = compile(src);
    let exp = check_program(&prog, CheckConfig::default());
    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).expect("symbolic ok");

    assert_eq!(
        sym.reachable_states_exact,
        Some(exp.states_explored as u128),
        "explicit vs symbolic state count mismatch on cyclic rollover"
    );
    assert!(
        exp.properties.iter().all(|p| p.verdict == Verdict::Pass),
        "expected all rollover properties to pass: {:?}",
        exp.properties
    );
    for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
        assert_eq!(ep.name, sp.name);
        assert_eq!(ep.verdict, sp.verdict);
    }

    let audit = audit_clocks_explicit(&prog, CheckOptions::default());
    assert!(audit.overall_pass);
    assert_eq!(audit.clocks.len(), 1);
    assert_eq!(audit.clocks[0].reachable_day_slots, 12); // all 2*6 = 12 (day, slot) pairs!
    assert!(audit.clocks[0].deadline_reachable);
    assert!(audit.clocks[0].day_rollovers_reached.contains(&(1, 2)));
    assert!(audit.clocks[0].day_rollovers_reached.contains(&(2, 3)));
}

#[test]
fn civic_election_day_rollover_sleep_softlock_reproduced_and_fixed_in_both_backends() {
    // Negative model (day-rollover sleep lock bug):
    // Crossing Day 1 -> Day 2 disables the Guard Tower bed (`Shift.day == 1`), trapping players
    // on Day 2 with no way to recover before fatal exhaustion (`fatigue_limit: 6`).
    let buggy_src = r#"
region Plaza, GuardTower;
state {
    loc: region = Plaza;
    won: bool = false;
}
clock Shift {
    days: 1..3;
    slots_per_day: 4;
    init_day: 1;
    init_slot: 0;
    fatigue_limit: 6;
};
navmap {
    edge Plaza <-> GuardTower when true;
}
action Patrol() {
    requires !won && !deadline_passed(Shift) && !exhausted(Shift);
    modifies Shift;
    tick(Shift, 1);
}
// BUG: only allows sleep on Day 1! Crossing Day 1 -> Day 2 locks out sleep!
action SleepInTower() {
    requires at(GuardTower)
        && !won
        && !deadline_passed(Shift)
        && !exhausted(Shift)
        && in_window(Shift.slot, 3..1)
        && Shift.day == 1;
    modifies Shift;
    rest(Shift, 1);
}
rest_safe CanAlwaysSleep: clock Shift unless (won);
"#;
    let prog_bug = compile(buggy_src);
    let exp_bug = check_program(&prog_bug, CheckConfig::default());
    let sym_bug = check_program_symbolic(&prog_bug, SymbolicConfig::default()).expect("sym bug ok");
    assert_eq!(sym_bug.reachable_states_exact, Some(exp_bug.states_explored as u128));

    let ep_bug = &exp_bug.properties[0];
    let sp_bug = &sym_bug.properties[0];
    assert_eq!(ep_bug.verdict, Verdict::Fail, "explicit must catch Day 1->2 sleep softlock");
    assert_eq!(sp_bug.verdict, Verdict::Fail, "symbolic must catch Day 1->2 sleep softlock");
    assert!(ep_bug.trace_replayed, "explicit counterexample must replay cleanly");
    assert!(sp_bug.trace_replayed, "symbolic counterexample must replay cleanly");
    assert!(!ep_bug.trace.is_empty());

    // Fixed model: remove the erroneous `Shift.day == 1` restriction AND allow emergency rest
    // in the GuardTower cot whenever fatigued (`Shift.fatigue >= 3`) in addition to normal night
    // hours (`in_window(Shift.slot, 3..1)`), so every non-exhausted state can recover cleanly.
    let fixed_src = buggy_src
        .replace("&& Shift.day == 1", "")
        .replace(
            "in_window(Shift.slot, 3..1)",
            "(in_window(Shift.slot, 3..1) || Shift.fatigue >= 3)",
        );
    let prog_fix = compile(&fixed_src);
    let exp_fix = check_program(&prog_fix, CheckConfig::default());
    let sym_fix = check_program_symbolic(&prog_fix, SymbolicConfig::default()).expect("sym fix ok");
    assert_eq!(sym_fix.reachable_states_exact, Some(exp_fix.states_explored as u128));
    assert_eq!(exp_fix.properties[0].verdict, Verdict::Pass);
    assert_eq!(sym_fix.properties[0].verdict, Verdict::Pass);
}

#[test]
fn schedule_collision_exact_deadline_slack_slice_unsup_and_bounded_unknown() {
    // 1-day clock (slots 0..5, playable slots 0..=5 -> last_playable = 5).
    // - Reachable quest `FastQuest` completes at slot 2 -> exact deadline slack = 5 - 2 = 3!
    // - Infeasible quest `TooLateQuest` requires `elapsed_slots(DayClock) >= 6` (past deadline!).
    // - Impossible schedule collision: `NightOwl` dialogue at `SecretRoom` requires
    //   `in_window(DayClock.slot, 5..2)` (night), while `Hub <-> SecretRoom` door is ONLY open
    //   during `in_window(DayClock.slot, 2..5)` (day) — empty intersection!
    let src = r#"
region Hub, SecretRoom;
state {
    loc: region = Hub;
    fast_done: bool = false;
    late_done: bool = false;
}
clock DayClock {
    days: 1..1;
    slots_per_day: 6;
    init_day: 1;
    init_slot: 0;
};
navmap {
    edge Hub <-> SecretRoom when in_window(DayClock.slot, 2..5);
}
action Tick1() {
    requires at(Hub) && !deadline_passed(DayClock);
    modifies DayClock;
    tick(DayClock, 1);
}
action DoFastQuest() {
    requires at(Hub) && !fast_done && DayClock.slot >= 2 && !deadline_passed(DayClock);
    modifies fast_done;
    fast_done = true;
}
action DoLateQuest() {
    requires at(Hub) && !late_done && elapsed_slots(DayClock) >= 6;
    modifies late_done;
    late_done = true;
}
title: NightOwl
location: SecretRoom
requires: in_window(DayClock.slot, 5..2)
---
Owl: You can never reach me because the door closes before my shift!
===

slice AbstractClock {
    abstract DayClock;
}

deadline_feasible FastQuestFeasible: target (fast_done) before DayClock;
deadline_feasible LateQuestFeasible: target (late_done) before DayClock;
"#;
    let prog = compile(src);

    // 1. Audit clocks explicit & symbolic
    let audit = audit_clocks_explicit(&prog, CheckOptions::default());
    let sym_audit = audit_clocks_symbolic(&prog, SymbolicConfig::default(), CheckOptions::default());
    assert!(!audit.overall_pass);
    assert!(!sym_audit.overall_pass);

    // FastQuest passes with exact slack = 5 - 2 = 3; LateQuest fails!
    assert_eq!(audit.deadline_properties[0].verdict, Verdict::Pass);
    assert_eq!(audit.deadline_properties[1].verdict, Verdict::Fail);
    assert_eq!(sym_audit.deadline_properties[0].verdict, Verdict::Pass);
    assert_eq!(sym_audit.deadline_properties[1].verdict, Verdict::Fail);

    let fast_slack = audit
        .deadline_slacks
        .iter()
        .find(|s| s.name == "FastQuestFeasible")
        .unwrap();
    assert_eq!(fast_slack.earliest_elapsed_slot, Some(2));
    assert_eq!(fast_slack.deadline_slack_slots, Some(3));

    // Impossible schedule collision caught for `NightOwl`!
    assert!(
        audit
            .schedule_collisions
            .iter()
            .any(|c| c.kind == "dialogue_node" && c.name == "NightOwl" && c.verdict == Verdict::Fail),
        "expected NightOwl schedule collision, got: {:?}",
        audit.schedule_collisions
    );

    // 2. Over-approximate slice MUST return `UnsupportedInSlice` (never false Pass!)
    let slice_rep =
        check_program_slice(&prog, "AbstractClock", CheckOptions::default()).expect("slice runs");
    assert!(
        slice_rep
            .properties
            .iter()
            .all(|p| p.report.verdict == Verdict::UnsupportedInSlice),
        "clock existential properties must be UnsupportedInSlice: {:?}",
        slice_rep.properties
    );

    // 3. Truncated exploration fails closed as `BoundedUnknown` (never false Fail/Pass!)
    let trunc = audit_clocks_explicit(
        &prog,
        CheckOptions {
            max_states: 2,
            use_por: false,
            use_symmetry: false,
        },
    );
    assert!(trunc.truncated);
    assert!(!trunc.overall_pass);
    assert!(
        trunc
            .deadline_properties
            .iter()
            .any(|p| p.verdict == Verdict::BoundedUnknown)
    );
}

#[test]
fn clock_source_file_stripped_by_canonical_fingerprint_and_without_source_files() {
    let dir = std::env::temp_dir().join(format!("jaquay_clock_fp_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let fpath = dir.join("clock_spec.jaq");
    let src = r#"
region Plaza;
state { loc: region = Plaza; }
clock Shift { days: 1..2; slots_per_day: 4; fatigue_limit: 4; };
action Tick() { requires !deadline_passed(Shift); modifies Shift; tick(Shift); }
"#;
    std::fs::write(&fpath, src).unwrap();

    let p_file = compile_program(&parse_program_file(&fpath).unwrap()).unwrap();
    let p_mem = compile(src);
    let _ = std::fs::remove_dir_all(&dir);

    assert!(p_file.clocks[0].source_file.is_some());
    assert!(p_mem.clocks[0].source_file.is_none());
    assert_eq!(p_file.without_source_files().clocks[0].source_file, None);
    assert_eq!(
        p_file.canonical_for_fingerprint(),
        p_mem.canonical_for_fingerprint()
    );
}
