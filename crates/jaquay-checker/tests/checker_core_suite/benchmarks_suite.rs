use std::path::PathBuf;

use jaquay_checker::{
    CheckConfig, CheckOptions, SymbolicConfig, Verdict, check_program, check_program_symbolic,
    check_program_with_options,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

fn load_benchmark(name: &str) -> jaquay_ir::CompiledProgram {
    let mut path = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    path.push("../../examples/benchmarks");
    path.push(name);
    let src = std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read benchmark {}: {e}", path.display()));
    let ast = parse_program(&src)
        .unwrap_or_else(|e| panic!("failed to parse benchmark {name}: {e}"));
    compile_program(&ast)
        .unwrap_or_else(|e| panic!("failed to compile benchmark {name}: {e}"))
}

fn assert_explicit_symbolic_parity(name: &str, expect_pass: bool, expected_states: usize) {
    let prog = load_benchmark(name);
    let exp = check_program(&prog, CheckConfig { max_states: 100_000 });
    assert!(!exp.truncated, "{name}: explicit exploration truncated");
    assert_eq!(
        exp.states_explored, expected_states,
        "{name}: explicit reachable state count mismatch"
    );
    assert_eq!(
        exp.overall_pass,
        expect_pass,
        "{name}: explicit overall verdict mismatch: {:#?}",
        exp.properties
    );

    // Every emitted trace in explicit mode must replay cleanly through the kernel.
    for p in &exp.properties {
        if !p.trace.is_empty() {
            assert!(
                p.trace_replayed,
                "{name}/{}: explicit trace failed kernel replay (len={})",
                p.name,
                p.trace.len()
            );
        }
    }

    // POR check: all safety/reachability/deadlock/invariant verdicts must match explicit.
    let por = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 100_000,
            use_por: true,
            ..Default::default()
        },
    );
    assert!(!por.truncated, "{name}: POR exploration truncated");
    for (ep, pp) in exp.properties.iter().zip(por.properties.iter()) {
        assert_eq!(ep.name, pp.name);
        if !ep.kind.starts_with("temporal") && ep.kind != "ctl" && ep.kind != "no_softlock" {
            assert_eq!(
                ep.verdict, pp.verdict,
                "{name}/{}: POR verdict {:?} != explicit {:?}",
                ep.name, pp.verdict, ep.verdict
            );
        }
    }

    // Symbolic ROBBD parity check.
    let sym = check_program_symbolic(&prog, SymbolicConfig::default())
        .unwrap_or_else(|e| panic!("{name}: symbolic ROBBD failed: {e}"));
    assert_eq!(
        sym.reachable_states_exact,
        Some(exp.states_explored as u128),
        "{name}: symbolic state count {:?} != explicit {}",
        sym.reachable_states_exact, exp.states_explored
    );
    assert_eq!(exp.properties.len(), sym.properties.len());
    for (ep, sp) in exp.properties.iter().zip(sym.properties.iter()) {
        assert_eq!(ep.name, sp.name);
        if sp.verdict == Verdict::UnsupportedInSymbolic {
            assert!(
                ep.kind.starts_with("temporal"),
                "{name}/{}: unexpected UnsupportedInSymbolic on kind {}",
                ep.name,
                ep.kind
            );
            continue;
        }
        assert_eq!(
            ep.verdict, sp.verdict,
            "{name}/{}: symbolic verdict {:?} != explicit {:?}",
            ep.name, sp.verdict, ep.verdict
        );
        if !sp.trace.is_empty() {
            assert!(
                sp.trace_replayed,
                "{name}/{}: symbolic trace failed kernel replay (len={})",
                ep.name,
                sp.trace.len()
            );
        }
    }
}

#[test]
fn water_jugs_classic_shortest_6_step_witness_and_parity() {
    assert_explicit_symbolic_parity("water_jugs.jaq", true, 16);

    let prog = load_benchmark("water_jugs.jaq");
    let exp = check_program(&prog, CheckConfig { max_states: 100_000 });
    let solved = exp
        .properties
        .iter()
        .find(|p| p.name == "Solved")
        .expect("Solved property");
    assert_eq!(solved.verdict, Verdict::Pass);
    // Shortest solution is exactly 6 transitions (7 states including <init>).
    assert_eq!(
        solved.trace.len(),
        7,
        "Water Jugs shortest solution must be 6 steps"
    );
    assert!(solved.trace_replayed);

    let sym = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();
    let sym_solved = sym
        .properties
        .iter()
        .find(|p| p.name == "Solved")
        .expect("Solved symbolic property");
    assert_eq!(
        sym_solved.trace.len(),
        7,
        "Water Jugs symbolic witness must also be shortest 6 steps"
    );
    assert!(sym_solved.trace_replayed);
}

#[test]
fn water_jugs_navmap_room_variant_parity() {
    assert_explicit_symbolic_parity("water_jugs_navmap.jaq", true, 54);

    let prog = load_benchmark("water_jugs_navmap.jaq");
    let exp = check_program(&prog, CheckConfig { max_states: 100_000 });
    let opened = exp
        .properties
        .iter()
        .find(|p| p.name == "VaultOpened")
        .expect("VaultOpened property");
    assert_eq!(opened.verdict, Verdict::Pass);
    assert_eq!(
        opened.trace.len(),
        11,
        "NavMap Water Jugs shortest solution is 10 steps"
    );
    assert!(opened.trace_replayed);
}

#[test]
fn dining_philosophers_deadlock_bug_and_fixed_parity() {
    // Buggy symmetric left-then-right variant MUST fail deadlock_free in 4 steps.
    assert_explicit_symbolic_parity("dining_philosophers_deadlock_bug.jaq", false, 34);
    let bug_prog = load_benchmark("dining_philosophers_deadlock_bug.jaq");
    let bug_rep = check_program(&bug_prog, CheckConfig { max_states: 100_000 });
    let no_dl = bug_rep
        .properties
        .iter()
        .find(|p| p.name == "NoDeadlock")
        .expect("NoDeadlock property");
    assert_eq!(no_dl.verdict, Verdict::Fail);
    assert_eq!(no_dl.trace.len(), 5);
    assert!(no_dl.trace_replayed);

    // Fixed asymmetric resource-ordering variant MUST pass safety, CTL, and strong-fair liveness.
    let fixed_prog = load_benchmark("dining_philosophers.jaq");
    let fixed_rep = check_program(&fixed_prog, CheckConfig { max_states: 100_000 });
    assert!(fixed_rep.overall_pass, "{:#?}", fixed_rep.properties);
    assert_explicit_symbolic_parity("dining_philosophers.jaq", true, fixed_rep.states_explored);
}

#[test]
fn leader_election_fixed_and_bug_parity() {
    assert_explicit_symbolic_parity("leader_election.jaq", true, 163);
    assert_explicit_symbolic_parity("leader_election_bug.jaq", false, 328);

    let bug_prog = load_benchmark("leader_election_bug.jaq");
    let bug_rep = check_program(&bug_prog, CheckConfig { max_states: 100_000 });
    let uniq = bug_rep
        .properties
        .iter()
        .find(|p| p.name == "UniqueLeader")
        .expect("UniqueLeader property");
    assert_eq!(uniq.verdict, Verdict::Fail);
    assert!(uniq.trace_replayed);
    assert_eq!(
        uniq.trace.len(),
        5,
        "4-step UniqueLeader violation trace"
    );
}

#[test]
fn symmetric_enum_resource_pool_orbit_reduction_and_lifting() {
    // Symmetric 4-agent shared-table arbitrator: proves full S_4 symmetry orbit collapse
    // with exact verdict parity and concrete lifted witness traces.
    let src = r#"
region Table;
symmetric enum Agent { A0, A1, A2, A3 }
enum Status { Idle, Seated, Done }

state {
    location: region = Table;
    status: map<Agent, Status> = { A0: Idle, A1: Idle, A2: Idle, A3: Idle };
    tokens: int[0..2] = 2;
}

action Acquire(a: Agent) {
    requires status[a] == Idle && tokens > 0;
    modifies status, tokens;
    status[a] = Seated;
    tokens = tokens - 1;
}

action Complete(a: Agent) {
    requires status[a] == Seated;
    modifies status, tokens;
    status[a] = Done;
    tokens = tokens + 1;
}

invariant TokenConservation:
    tokens + (count a in Agent :: status[a] == Seated) == 2;
deadlock_free Progress unless (forall a in Agent :: status[a] == Done);
reachable AllDone: forall a in Agent :: status[a] == Done;
"#;
    let ast = parse_program(src).unwrap();
    let prog = compile_program(&ast).unwrap();

    let raw = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 100_000,
            use_symmetry: false,
            ..Default::default()
        },
    );
    let sym_red = check_program_with_options(
        &prog,
        CheckOptions {
            max_states: 100_000,
            use_symmetry: true,
            ..Default::default()
        },
    );
    let robbd = check_program_symbolic(&prog, SymbolicConfig::default()).unwrap();

    assert!(raw.overall_pass);
    assert!(sym_red.overall_pass);
    assert!(robbd.overall_pass);
    assert_eq!(robbd.reachable_states_exact, Some(raw.states_explored as u128));
    assert!(
        sym_red.states_explored < raw.states_explored,
        "expected S_4 symmetry reduction to shrink {} states, got {}",
        raw.states_explored,
        sym_red.states_explored
    );
    for p in &sym_red.properties {
        if !p.trace.is_empty() {
            assert!(p.trace_replayed);
        }
    }
}
