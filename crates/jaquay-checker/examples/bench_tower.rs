use jaquay_checker::{CheckConfig, StateGraph, check_program};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use std::time::Instant;

fn main() {
    let src = include_str!("../../../examples/clockwork_tower/tower.jaq");
    let ast = parse_program(src).expect("tower.jaq parses");
    let prog = compile_program(&ast).expect("tower.jaq compiles");
    let cfg = CheckConfig::default();

    // Warmup
    let rep = check_program(&prog, cfg);
    assert!(rep.overall_pass, "tower.jaq must pass");
    println!(
        "tower.jaq: {} states, {} transitions, {} properties, overall_pass={}",
        rep.states_explored,
        rep.transitions_explored,
        rep.properties.len(),
        rep.overall_pass
    );

    let runs = 5;
    let mut explore_ms = Vec::with_capacity(runs);
    let mut total_ms = Vec::with_capacity(runs);

    for _ in 0..runs {
        let t0 = Instant::now();
        let _g = StateGraph::explore(&prog, cfg);
        explore_ms.push(t0.elapsed().as_secs_f64() * 1000.0);

        let t1 = Instant::now();
        let r = check_program(&prog, cfg);
        assert!(r.overall_pass);
        total_ms.push(t1.elapsed().as_secs_f64() * 1000.0);
    }

    explore_ms.sort_by(|a, b| a.total_cmp(b));
    total_ms.sort_by(|a, b| a.total_cmp(b));
    let med_explore = explore_ms[runs / 2];
    let med_total = total_ms[runs / 2];
    let min_explore = explore_ms[0];
    let min_total = total_ms[0];
    println!(
        "explore: median={med_explore:.2} ms, min={min_explore:.2} ms (all: {explore_ms:.2?})"
    );
    println!(
        "check_program: median={med_total:.2} ms, min={min_total:.2} ms (all: {total_ms:.2?})"
    );
}
