//! Compiles and executes the generated Rust module for `tagged_world.jaq` and verifies
//! bit-for-bit parity between `StateSnapshot::is_<tag>()` / `GameRuntime::is_<tag>()` and
//! `jaquay_ir::eval_bool` across every reachable state (Hard-Core Invariant I1 & I-Tag3).

mod generated_tagged {
    include!("fixtures/generated_tagged_world.rs");
}

use generated_tagged::*;
use jaquay_codegen::generate_rust_module;
use jaquay_ir::{EvalCtx, compile_program, eval_bool};
use jaquay_lang::parse_program;
use jaquay_runtime::{DEFAULT_MAX_STATES, Exploration};

#[test]
fn generated_tagged_world_zero_drift_and_exhaustive_state_parity() {
    let src = include_str!("fixtures/tagged_world.jaq");
    let ast = parse_program(src).expect("parse tagged_world");
    let prog = compile_program(&ast).expect("compile tagged_world");
    let fresh = generate_rust_module(&prog);
    let committed = include_str!("fixtures/generated_tagged_world.rs");
    assert_eq!(fresh, committed, "generated_tagged_world.rs drifted from tagged_world.jaq");

    // Exhaustive differential oracle over EVERY reachable state!
    let ex = Exploration::explore(&prog, DEFAULT_MAX_STATES);
    assert!(!ex.is_truncated());
    assert!(ex.state_count() >= 4, "expected non-trivial reachable state space");

    let mut saw_true_betrayed = false;
    let mut saw_false_betrayed = false;
    let mut saw_true_vault = false;
    let mut saw_true_talking = false;

    ex.for_each_state(|_, st| {
        let snap = snapshot_of(st);
        let oracle_betrayed = eval_bool(&prog.tags[0].expr, EvalCtx::new(&prog, st)).unwrap();
        let oracle_vault = eval_bool(&prog.tags[1].expr, EvalCtx::new(&prog, st)).unwrap();
        let oracle_talking = eval_bool(&prog.tags[2].expr, EvalCtx::new(&prog, st)).unwrap();

        assert_eq!(snap.is_betrayed_guild_armed(), oracle_betrayed);
        assert_eq!(snap.is_can_reach_vault(), oracle_vault);
        assert_eq!(snap.is_talking_now(), oracle_talking);

        saw_true_betrayed |= oracle_betrayed;
        saw_false_betrayed |= !oracle_betrayed;
        saw_true_vault |= oracle_vault;
        saw_true_talking |= oracle_talking;
    });

    assert!(saw_true_betrayed && saw_false_betrayed);
    assert!(saw_true_vault);
    assert!(saw_true_talking);

    // Live GameRuntime parity including `visited(Sage)` (`is_met_sage`)!
    let mut rt = GameRuntime::new();
    assert!(!rt.is_betrayed_guild_armed());
    assert!(!rt.is_can_reach_vault());
    assert!(!rt.is_talking_now());
    assert!(!rt.is_met_sage());

    rt.talk(DialogueNodeId::Sage).expect("enter Sage");
    assert!(rt.is_talking_now());
    assert!(rt.snapshot().is_talking_now());
    assert!(rt.is_met_sage());

    rt.choose(0).expect("choose Nod");
    assert!(!rt.is_talking_now());
    assert!(rt.is_met_sage());

    rt.perform(WorldAction::ArmAndBetray).expect("ArmAndBetray");
    assert!(rt.is_betrayed_guild_armed());
    assert!(rt.snapshot().is_betrayed_guild_armed());
    assert!(rt.is_can_reach_vault());
    assert!(rt.snapshot().is_can_reach_vault());
    assert!(rt.is_met_sage());
}
