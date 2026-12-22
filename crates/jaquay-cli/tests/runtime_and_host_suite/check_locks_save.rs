//! SaveState round-trip and fail-closed tamper-rejection tests for inline Yarn check locks (#5).

use jaquay_ir::{CheckLockState, TransitionLabel, compile_program, step_all_enabled};
use jaquay_lang::parse_program;
use jaquay_runtime::{load_state_json, reseal_save_json, save_state_json};

#[test]
fn save_state_round_trips_white_and_red_check_locks_and_rejects_tampering() {
    let src = r#"
        region Gate;
        state {
            loc: region = Gate;
            logic: int[0..2] = 0;
            gate_open: bool = false;
        }
        action Study() {
            requires logic < 2;
            modifies logic;
            logic += 1;
        }
        title: Guard
        location: Gate
        requires: !gate_open
        modifies: gate_open
        ---
        Guard: Halt.
        -> Persuade <<white_check PersuadeGuard on logic>>
            <<pass>>
                <<set gate_open = true>>
            <<fail>>
                Guard: No.
            <<endcheck>>
        -> Bluff <<red_check BluffGuard>>
            <<pass>>
                <<set gate_open = true>>
            <<fail>>
                Guard: Caught!
            <<endcheck>>
        -> Leave
            Guard: Bye.
        ===
        invariant LogicOk: logic >= 0 && logic <= 2;
    "#;
    let ast = parse_program(src).expect("parse ok");
    let prog = compile_program(&ast).expect("compile ok");

    // Enter Guard and fail PersuadeGuard at watermark 0
    let s0 = prog.initial_state();
    let enter = step_all_enabled(&prog, &s0)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .unwrap();
    let failed_white = step_all_enabled(&prog, &enter.next_state)
        .into_iter()
        .find(|s| {
            matches!(
                &s.label,
                TransitionLabel::ChooseDialogue { outcomes, .. }
                    if outcomes.iter().any(|o| o == "PersuadeGuard::Fail")
            )
        })
        .unwrap()
        .next_state;
    assert_eq!(
        failed_white.check_locks[0],
        CheckLockState::LockedAtWatermark(0)
    );

    // Save & reload deterministically
    let saved = save_state_json(&prog, &failed_white);
    assert!(saved.contains("\"check_locks\""));
    assert!(saved.contains("\"locked_at\": 0"));
    let loaded = load_state_json(&prog, &saved).expect("valid save must load cleanly");
    assert_eq!(loaded, failed_white);

    // Tamper test 1: replace White Check's `{"locked_at": 0}` with Red-only `"locked"` + reseal!
    let tampered_white = saved.replace("{\n      \"locked_at\": 0\n    }", "\"locked\"");
    let tampered_white = reseal_save_json(&tampered_white).unwrap();
    let err = load_state_json(&prog, &tampered_white)
        .expect_err("White check cannot hold Red-only LockedPermanent state");
    assert!(err.to_string().contains("white check 'PersuadeGuard'"));

    // Tamper test 2: put `{"locked_at": 1}` on Red check `BluffGuard` + reseal!
    let tampered_red = saved.replace("\"BluffGuard\": \"open\"", "\"BluffGuard\": {\"locked_at\": 1}");
    let tampered_red = reseal_save_json(&tampered_red).unwrap();
    let err = load_state_json(&prog, &tampered_red)
        .expect_err("Red check cannot hold White-only LockedAtWatermark state");
    assert!(err.to_string().contains("red check 'BluffGuard'"));
}
