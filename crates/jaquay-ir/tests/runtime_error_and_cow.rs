//! Severe verification Oracle 4 for Stage 2:
//! - Copy-on-write (`StateVars` backed by `Arc<[Value]>`) shares allocations on clone and no-op
//!   writes, and NEVER aliases or mutates prior snapshots when a derived state is modified.
//! - Every `RuntimeError::ActionBlocked` returned by `execute_specific_action_*` /
//!   `available_action_picks` carries the exact `BlockReason` returned by `explain_blocked_action`.

use jaquay_ir::{
    BlockReason, RuntimeError, Value, available_action_picks, compile_program,
    execute_specific_action_sampled, execute_specific_action_with_args,
    execute_specific_action_with_picks, explain_blocked_action, step_all_enabled,
};
use jaquay_lang::parse_program;

const SPEC: &str = r#"
enum Gem { Ruby, Sapphire }
region Hub, Vault;

state {
    loc: region = Hub;
    hp: int[0..10] = 5;
    bag: set<Gem> = {Ruby, Sapphire};
    flag: bool = false;
}

navmap {
    edge Hub <-> Vault when flag;
}

action NoOp() {
    requires true;
    modifies hp;
    hp = hp;
}

action DrawGem() {
    requires at(Hub) else "Return to the Hub.";
    requires !is_empty(bag) else "The bag is empty.";
    modifies bag, hp;
    sample g from bag {
        hp = clamp(hp + 1, 0, 10);
    }
}

action Unlock() {
    requires hp >= 7 else "Need 7 HP.";
    modifies flag;
    flag = true;
}

title: Keeper
location: Hub
modifies: hp
---
Keeper: Welcome!
-> Rest (+1 HP)
    <<set hp = clamp(hp + 1, 0, 10)>>
-> Just chat (no mutation)
    Keeper: Safe travels.
===
"#;

#[test]
fn cow_state_vars_share_on_clone_and_isolate_on_write() {
    let ast = parse_program(SPEC).expect("parse");
    let prog = compile_program(&ast).expect("compile");

    let s0 = prog.initial_state();
    let s0_clone = s0.clone();
    assert!(
        s0.vars.ptr_eq(&s0_clone.vars),
        "cloning WorldState must O(1) share StateVars"
    );

    // No-op action (`hp = hp`) must NOT allocate a new StateVars buffer!
    let noop = execute_specific_action_with_args(&prog, &s0, 0, &[], None).expect("NoOp");
    assert!(
        noop.next_state.vars.ptr_eq(&s0.vars),
        "no-op assignment must skip COW allocation"
    );

    // Entering dialogue pauses at choice without mutating vars: both `next_state.vars` and
    // `dialogue.entry_vars` share `s0.vars` with zero allocation!
    let talk_step = step_all_enabled(&prog, &s0)
        .into_iter()
        .find(|s| matches!(s.label, jaquay_ir::TransitionLabel::EnterDialogue { .. }))
        .expect("Keeper dialogue enabled");
    let cursor = talk_step.next_state.dialogue.as_ref().expect("paused at choice");
    assert!(talk_step.next_state.vars.ptr_eq(&s0.vars));
    assert!(cursor.entry_vars.ptr_eq(&s0.vars));

    // Taking the mutating choice MUST trigger COW without mutating `s0` or `cursor.entry_vars`!
    let hp_before = s0.vars[1];
    let rest_step = step_all_enabled(&prog, &talk_step.next_state)
        .into_iter()
        .find(|s| matches!(&s.label, jaquay_ir::TransitionLabel::ChooseDialogue { label, .. } if label.contains("Rest")))
        .expect("Rest choice");
    assert!(!rest_step.next_state.vars.ptr_eq(&s0.vars));
    assert_eq!(rest_step.next_state.vars[1], Value::Int(6));
    assert_eq!(s0.vars[1], hp_before, "COW must never alias prior snapshot");
    assert_eq!(
        cursor.entry_vars[1], hp_before,
        "COW must never alias DialogueCursor.entry_vars"
    );
}

#[test]
fn typed_runtime_errors_preserve_exact_block_reason_and_invalid_picks() {
    let ast = parse_program(SPEC).expect("parse");
    let prog = compile_program(&ast).expect("compile");
    let s0 = prog.initial_state();

    // Unlock is blocked because hp == 5 < 7.
    let unlock_id = 2u16;
    let expected_reason =
        explain_blocked_action(&prog, &s0, unlock_id, &[]).expect("Unlock must be blocked");
    let mut rng = 42u64;
    for err in [
        execute_specific_action_with_args(&prog, &s0, unlock_id, &[], None).unwrap_err(),
        execute_specific_action_sampled(&prog, &s0, unlock_id, &[], None, &mut rng).unwrap_err(),
        execute_specific_action_with_picks(&prog, &s0, unlock_id, &[], None, &[]).unwrap_err(),
        available_action_picks(&prog, &s0, unlock_id, &[], None).unwrap_err(),
    ] {
        assert_eq!(err.block_reason(), Some(&expected_reason));
        match &err {
            RuntimeError::ActionBlocked { action, reason } => {
                assert_eq!(action, "Unlock");
                assert_eq!(reason, &expected_reason);
                assert!(matches!(reason, BlockReason::FailedRequires { clauses } if clauses.len() == 1));
            }
            other => panic!("expected ActionBlocked, got {other:?}"),
        }
    }

    // Draw Ruby, then requesting Ruby again must return typed `RuntimeError::InvalidPick`.
    let draw_id = 1u16;
    let step1 = execute_specific_action_with_picks(&prog, &s0, draw_id, &[], None, &[(0, 0)])
        .expect("draw Ruby");
    let dup_err = execute_specific_action_with_picks(
        &prog,
        &step1.next_state,
        draw_id,
        &[],
        None,
        &[(0, 0)],
    )
    .unwrap_err();
    assert_eq!(
        dup_err,
        RuntimeError::InvalidPick {
            action: "DrawGem".into(),
            expected_picks: vec![(0, 0)],
        }
    );
}
