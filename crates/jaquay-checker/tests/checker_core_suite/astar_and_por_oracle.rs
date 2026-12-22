//! Differential verification oracles for A*-guided search, state-local guarded POR,
//! and >16-region ROBBD symbolic verification.

use jaquay_checker::{
    AStarConfig, CheckConfig, CheckOptions, SymbolicConfig, Verdict, check_program,
    check_program_guided, check_program_symbolic, check_program_with_options, search_goal_astar,
};
use jaquay_ir::{IrProperty, compile_program};
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    compile_program(&parse_program(src).expect("parse")).expect("compile")
}

#[test]
fn astar_admissible_finds_exact_shortest_witness_with_fewer_expansions_than_bfs() {
    // Hub with 6 decoy dead-end branches (each having a toggle switch -> 2^6 = 64 noise states
    // near the start!) plus a 5-hop corridor to Vault. Admissible A* (`w = 1`) with NavMap
    // hop heuristic steers straight down the corridor instead of expanding all decoy toggles!
    let src = r#"
region Start, D1, D2, D3, D4, C1, C2, C3, C4, Vault;

state {
    loc: region = Start;
    f1: bool = false;
    f2: bool = false;
    f3: bool = false;
    f4: bool = false;
}

navmap {
    edge Start <-> D1 when true;
    edge Start <-> D2 when true;
    edge Start <-> D3 when true;
    edge Start <-> D4 when true;
    edge Start <-> C1 when true;
    edge C1 <-> C2 when true;
    edge C2 <-> C3 when true;
    edge C3 <-> C4 when true;
    edge C4 <-> Vault when true;
}

action Flip1() { requires at(D1) && !f1; modifies f1; f1 = true; }
action Flip2() { requires at(D2) && !f2; modifies f2; f2 = true; }
action Flip3() { requires at(D3) && !f3; modifies f3; f3 = true; }
action Flip4() { requires at(D4) && !f4; modifies f4; f4 = true; }

reachable ReachVault: EF at(Vault);
"#;
    let prog = compile(src);
    let bfs_rep = check_program(&prog, CheckConfig::default());
    let bfs_prop = bfs_rep
        .properties
        .iter()
        .find(|p| p.name == "ReachVault")
        .expect("ReachVault");
    assert_eq!(bfs_prop.verdict, Verdict::Pass);
    let bfs_steps = bfs_prop.trace.len() - 1;

    let goal_expr = match &prog.properties[0] {
        IrProperty::Reachable { expr, .. } => expr,
        _ => panic!("expected reachable"),
    };
    let astar_res = search_goal_astar(
        &prog,
        goal_expr,
        false,
        AStarConfig {
            max_states: 100_000,
            weight: 1,
        },
    );
    assert!(astar_res.found);
    assert!(astar_res.trace_replayed, "A* trace must pass kernel replay");
    assert_eq!(
        astar_res.steps_to_goal,
        Some(bfs_steps),
        "Admissible A* (w=1) must match exact BFS shortest witness length"
    );
    assert!(
        astar_res.states_expanded < bfs_rep.states_explored,
        "A* should expand strictly fewer states ({}) than full BFS ({})",
        astar_res.states_expanded,
        bfs_rep.states_explored
    );
}

#[test]
fn astar_guided_finds_invariant_counterexample_and_fails_closed_on_truncation() {
    let src = r#"
region A, B, C, D, Trap;

state {
    loc: region = A;
    cursed: bool = false;
}

navmap {
    edge A <-> B when true;
    edge B <-> C when true;
    edge C <-> D when true;
    edge D <-> Trap when true;
}

action TriggerCurse() {
    requires at(Trap) && !cursed;
    modifies cursed;
    cursed = true;
}

invariant NeverCursed: !cursed;
reachable CanReachTrap: EF at(Trap);
"#;
    let prog = compile(src);

    // 1. With enough budget, A* finds replayed counterexample for NeverCursed and witness for CanReachTrap.
    let guided = check_program_guided(
        &prog,
        AStarConfig {
            max_states: 5_000,
            weight: 2,
        },
    );
    assert!(!guided.overall_pass);
    let inv = guided
        .properties
        .iter()
        .find(|p| p.name == "NeverCursed")
        .expect("NeverCursed");
    assert_eq!(inv.verdict, Verdict::Fail);
    assert!(inv.trace_replayed, "counterexample must pass kernel replay");
    let reach = guided
        .properties
        .iter()
        .find(|p| p.name == "CanReachTrap")
        .expect("CanReachTrap");
    assert_eq!(reach.verdict, Verdict::Pass);
    assert!(reach.trace_replayed);

    // 2. With tiny state budget (max_states = 2), MUST fail closed as BoundedUnknown (never Pass!).
    let bounded = check_program_guided(
        &prog,
        AStarConfig {
            max_states: 2,
            weight: 1,
        },
    );
    assert!(bounded.truncated);
    assert!(!bounded.overall_pass);
    let inv_b = bounded
        .properties
        .iter()
        .find(|p| p.name == "NeverCursed")
        .expect("NeverCursed");
    assert_eq!(
        inv_b.verdict,
        Verdict::BoundedUnknown,
        "truncated A* must never falsely promote invariant to Pass"
    );
}

#[test]
fn state_local_loc_frozen_por_reduces_states_and_matches_bfs_verdicts() {
    // Inside locked Vault (Move disabled until `door_open`), 4 independent invisible levers
    // each read `at(Vault)` (`loc`). When `loc` is frozen, state-local C1 reduces the 4! = 24
    // lever interleavings while preserving every property verdict identically to full BFS!
    let src = r#"
region Vault, Exit;

state {
    loc: region = Vault;
    a: bool = false;
    b: bool = false;
    c: bool = false;
    d: bool = false;
    escaped: bool = false;
}

navmap {
    edge Vault <-> Exit when escaped;
}

action PullA() { requires at(Vault) && !a; modifies a; a = true; }
action PullB() { requires at(Vault) && !b; modifies b; b = true; }
action PullC() { requires at(Vault) && !c; modifies c; c = true; }
action PullD() { requires at(Vault) && !d; modifies d; d = true; }

action Finish() {
    requires at(Vault) && !escaped;
    modifies escaped;
    escaped = true;
}

deadlock_free NoDeadlock;
no_softlock AlwaysEscapable: AG (!escaped => EF escaped);
reachable CanReachExit: EF at(Exit);
"#;
    let prog = compile(src);
    let full = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 50_000,
            use_symmetry: true,
            use_por: false,
        },
    );
    let por = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 50_000,
            use_symmetry: true,
            use_por: true,
        },
    );
    assert_eq!(full.overall_pass, por.overall_pass);
    assert!(full.overall_pass);
    for (fp, pp) in full.properties.iter().zip(por.properties.iter()) {
        assert_eq!(fp.name, pp.name);
        assert_eq!(fp.verdict, pp.verdict);
    }
    assert!(
        por.states_explored < full.states_explored,
        "state-local loc-frozen POR should reduce states ({} vs full {})",
        por.states_explored,
        full.states_explored
    );
}

#[test]
fn robbd_symbolic_supports_20_regions_with_can_reach_matching_explicit_bfs() {
    // 20 regions (> old 16-region limit!) with a mid-chain key gate and `can_reach(R19)` predicate!
    let src = r#"
region R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12, R13, R14, R15, R16, R17, R18, R19;

state {
    loc: region = R0;
    has_key: bool = false;
    done: bool = false;
}

navmap {
    edge R0 <-> R1 when true;
    edge R1 <-> R2 when true;
    edge R2 <-> R3 when true;
    edge R3 <-> R4 when true;
    edge R4 <-> R5 when true;
    edge R5 <-> R6 when true;
    edge R6 <-> R7 when true;
    edge R7 <-> R8 when true;
    edge R8 <-> R9 when true;
    edge R9 <-> R10 when has_key;
    edge R10 <-> R11 when true;
    edge R11 <-> R12 when true;
    edge R12 <-> R13 when true;
    edge R13 <-> R14 when true;
    edge R14 <-> R15 when true;
    edge R15 <-> R16 when true;
    edge R16 <-> R17 when true;
    edge R17 <-> R18 when true;
    edge R18 <-> R19 when true;
}

action TakeKey() {
    requires at(R5) && !has_key;
    modifies has_key;
    has_key = true;
}

action Complete() {
    requires at(R19) && !done;
    modifies done;
    done = true;
}

deadlock_free NeverStuck;
invariant KeyRequiredForEnd: can_reach(R19) => has_key;
no_softlock Completable: AG (!done => EF done);
reachable CanFinish: EF done;
"#;
    let prog = compile(src);
    let explicit = check_program(&prog, CheckConfig::default());
    let symbolic = check_program_symbolic(&prog, SymbolicConfig::default())
        .expect("20-region ROBBD symbolic check must succeed (limit raised to 64)");

    assert_eq!(explicit.overall_pass, symbolic.overall_pass);
    assert!(symbolic.overall_pass);
    for (ep, sp) in explicit.properties.iter().zip(symbolic.properties.iter()) {
        assert_eq!(ep.name, sp.name);
        assert_eq!(ep.verdict, sp.verdict);
    }
}
