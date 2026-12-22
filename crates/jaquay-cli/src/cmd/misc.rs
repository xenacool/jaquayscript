use crate::cmd::print_property;
use crate::sim;
use jaquay_checker::{
    CheckOptions, FuzzConfig, TopologyLintReport, TopologyLintSeverity, Verdict, fuzz_program,
    lint_navmap_topology,
};
use jaquay_codegen::{
    export_navmap_manifest, generate_rust_module, navmap_manifest, render_expr,
};
use jaquay_ir::CompiledProgram;
use std::fs;
use std::io::{BufRead, IsTerminal};
use std::process::ExitCode;

pub fn run_codegen(compiled: &CompiledProgram, args: &[String]) -> ExitCode {
    let rust_src = generate_rust_module(compiled);
    if let Some(pos) = args.iter().position(|a| a == "--out") {
        let Some(out_path) = args.get(pos + 1) else {
            eprintln!("error: --out requires a destination file path");
            return ExitCode::from(2);
        };
        if let Err(e) = fs::write(out_path, &rust_src) {
            eprintln!("error: failed to write '{out_path}': {e}");
            return ExitCode::from(2);
        }
        println!("Generated Dafny-style Rust host integration module at {out_path}");
    } else {
        print!("{rust_src}");
    }
    ExitCode::SUCCESS
}

pub fn run_fuzz(compiled: &CompiledProgram, path: &str, args: &[String]) -> ExitCode {
    let mut cfg = FuzzConfig::default();
    let mut json_out = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--steps" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse().ok()) {
                    cfg.max_steps = v;
                } else {
                    eprintln!("error: --steps expects an integer");
                    return ExitCode::from(2);
                }
            }
            "--restarts" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse().ok()) {
                    cfg.max_restarts = v;
                } else {
                    eprintln!("error: --restarts expects an integer");
                    return ExitCode::from(2);
                }
            }
            "--seed" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse().ok()) {
                    cfg.seed = v;
                } else {
                    eprintln!("error: --seed expects a u64 integer");
                    return ExitCode::from(2);
                }
            }
            other => {
                eprintln!("error: unknown flag '{other}'");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    let report = fuzz_program(compiled, cfg);
    let found_bug = !report.runtime_errors.is_empty() || !report.findings.is_empty();
    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("fuzz report serializes")
        );
    } else {
        println!("=== JaquayScript Coverage-Guided Fuzzing Report: {path} ===");
        println!(
            "Executed: {} steps, {} restarts, {} unique states (seed={})",
            report.steps_executed,
            report.restarts_executed,
            report.unique_states_seen,
            report.seed
        );
        println!();
        for err in &report.runtime_errors {
            print_property(err);
        }
        for f in &report.findings {
            print_property(f);
        }
        if !found_bug {
            println!(
                "FUZZ RESULT: 0 counterexamples found (NOTE: bounded fuzzing is NOT a proof of correctness)."
            );
        } else {
            println!(
                "FUZZ RESULT: [BUGS FOUND] {} verified counterexample(s) replayed through jaquay-ir.",
                report.runtime_errors.len() + report.findings.len()
            );
        }
    }
    if found_bug {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

pub fn run_navmap(compiled: &CompiledProgram, path: &str, args: &[String]) -> ExitCode {
    let mut json_out = false;
    let mut lint_topology = false;
    let mut strict = false;
    let mut goal_override: Option<String> = None;
    let mut max_states: Option<usize> = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--lint-topology" => lint_topology = true,
            "--strict" => strict = true,
            "--goal" => {
                i += 1;
                let Some(g) = args.get(i) else {
                    eprintln!("error: --goal expects a region name");
                    return ExitCode::from(2);
                };
                goal_override = Some(g.clone());
            }
            "--max-states" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(v) if v > 0 => max_states = Some(v),
                    _ => {
                        eprintln!("error: --max-states expects a positive integer");
                        return ExitCode::from(2);
                    }
                }
            }
            other => {
                eprintln!("error: unknown flag '{other}'");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    if lint_topology {
        let opts = CheckOptions {
            max_states: max_states.unwrap_or(100_000),
            ..CheckOptions::default()
        };
        let report = match lint_navmap_topology(compiled, opts, goal_override.as_deref()) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("error: {e}");
                return ExitCode::from(2);
            }
        };
        if json_out {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("topology report serializes")
            );
        } else {
            print_topology_lint_report(path, &report, strict);
        }
        let passed = if strict {
            report.strict_pass
        } else {
            report.overall_pass
        };
        return if passed {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }
    if json_out {
        let out = match max_states {
            Some(cap) => serde_json::to_string_pretty(&navmap_manifest(compiled, cap))
                .expect("manifest serializes"),
            None => export_navmap_manifest(compiled),
        };
        println!("{out}");
        return ExitCode::SUCCESS;
    }
    println!("=== NavMap Topology: {path} ===");
    println!("Regions ({}): {}", compiled.regions.len(), compiled.regions.join(", "));
    println!("Directed Edges ({}):", compiled.nav_edges.len());
    for e in &compiled.nav_edges {
        println!(
            "  {} -> {}  when {}",
            compiled.regions[e.from as usize],
            compiled.regions[e.to as usize],
            render_expr(compiled, &e.guard)
        );
    }
    ExitCode::SUCCESS
}

fn print_topology_lint_report(path: &str, r: &TopologyLintReport, strict: bool) {
    println!("=== JaquayScript Legacy Dungeon Jaquaying & Spatial Topology Lint: {path} ===");
    println!(
        "Regions: {} | Undirected edges: {} | Directed edges: {} | Components: {}",
        r.num_regions, r.num_undirected_edges, r.num_directed_edges, r.connected_components
    );
    println!(
        "Cyclomatic complexity (E-V+2C): {} | Cycle rank (E-V+C): {} | Gated edges: {} | One-way edges: {}",
        r.cyclomatic_complexity, r.cycle_rank, r.num_gated_edges, r.num_one_way_edges
    );
    if let Some(anchor) = &r.anchor_region {
        println!(
            "Anchor hub: '{}' | Anchor loopbacks: {} | States explored: {} (truncated={})",
            anchor, r.anchor_loopbacks, r.states_explored, r.truncated
        );
    }
    if !r.hub_metrics.is_empty() {
        println!();
        println!("Hub-convergence metrics:");
        for h in &r.hub_metrics {
            let tag = if h.is_anchor { " [anchor]" } else { "" };
            println!(
                "  {}{}: deg={}, non_bridge_deg={}, cycles_through={}",
                h.region, tag, h.undirected_degree, h.non_bridge_degree, h.anchor_cycles_through
            );
        }
    }
    if !r.shortcuts.is_empty() {
        println!();
        println!("Gated shortcuts & progression gates ({}):", r.shortcuts.len());
        for s in &r.shortcuts {
            let arrow = if s.is_bidirectional_pair { "<->" } else { "->" };
            let badge = if s.low_value { "[LOW-VALUE]" } else { "[OK]" };
            let detour = match (s.hops_without_shortcut, s.hops_saved) {
                (Some(d), Some(saved)) => format!("detour={d}, saves={saved} hop(s)"),
                _ => "progression gate (no alternate route)".into(),
            };
            println!(
                "  {badge} {} {arrow} {} [{}] ({detour})",
                s.from, s.to, s.classification
            );
        }
    }
    if !r.entry_vectors.is_empty() {
        println!();
        println!("Entry-vector independence (Menger min-cut):");
        for ev in &r.entry_vectors {
            let cap_mark = if ev.simple_paths_capped { "+" } else { "" };
            println!(
                "  {} -> {}: min_edge_cut={}, min_vertex_cut={}, simple_paths={}{}",
                ev.entrance, ev.goal, ev.min_edge_cut, ev.min_vertex_cut, ev.simple_path_count, cap_mark
            );
        }
    }
    if !r.spatial_var_deltas.is_empty() {
        println!();
        println!("Macro-state navmesh deltas:");
        for sv in &r.spatial_var_deltas {
            let badge = match sv.verdict {
                Verdict::Pass => "[PASS]",
                Verdict::Fail => "[FAIL]",
                Verdict::BoundedUnknown => "[UNKNOWN]",
                _ => "[INFO]",
            };
            println!("  {badge} {}: {}", sv.var_name, sv.detail);
        }
    }
    if !r.phase_nav_deltas.is_empty() {
        println!();
        println!("World-phase navmesh deltas:");
        for pd in &r.phase_nav_deltas {
            println!(
                "  {} -> {}: +{} opened, -{} closed",
                pd.from_phase, pd.to_phase, pd.edges_opened, pd.edges_closed
            );
        }
    }
    if !r.findings.is_empty() {
        println!();
        println!("Lint findings ({}):", r.findings.len());
        for f in &r.findings {
            let sev = match f.severity {
                TopologyLintSeverity::Error => "ERROR",
                TopologyLintSeverity::Warning => "WARN",
            };
            println!("  [{sev}:{}] ({}) {}", f.code, f.subject, f.detail);
        }
    }
    let passed = if strict { r.strict_pass } else { r.overall_pass };
    println!();
    println!(
        "Overall topology lint{}: {}",
        if strict { " (strict)" } else { "" },
        if passed { "PASS" } else { "FAIL" }
    );
}

pub fn run_sim(compiled: &jaquay_ir::CompiledProgram, path: &str, flags: &[String]) -> ExitCode {
    let mut script: Option<String> = None;
    let mut replay_failure: Option<String> = None;
    let mut max_states: usize = 100_000;
    let mut i = 0;
    while i < flags.len() {
        match flags[i].as_str() {
            "--script" => {
                let Some(s) = flags.get(i + 1) else {
                    eprintln!("error: --script expects a \"cmd1; cmd2\" string");
                    return ExitCode::from(2);
                };
                script = Some(s.clone());
                i += 1;
            }
            "--script-file" => {
                let Some(p) = flags.get(i + 1) else {
                    eprintln!("error: --script-file expects a path");
                    return ExitCode::from(2);
                };
                match fs::read_to_string(p) {
                    Ok(s) => script = Some(s),
                    Err(e) => {
                        eprintln!("error: failed to read '{p}': {e}");
                        return ExitCode::from(2);
                    }
                }
                i += 1;
            }
            "--replay-failure" => {
                let Some(prop) = flags.get(i + 1) else {
                    eprintln!("error: --replay-failure expects a property name");
                    return ExitCode::from(2);
                };
                replay_failure = Some(prop.clone());
                i += 1;
            }
            "--max-states" => {
                i += 1;
                if let Some(v) = flags.get(i).and_then(|s| s.parse().ok()) {
                    max_states = v;
                } else {
                    eprintln!("error: --max-states expects an integer");
                    return ExitCode::from(2);
                }
            }
            other => {
                eprintln!("error: unknown flag '{other}'");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    if replay_failure.is_some() && script.is_some() {
        eprintln!("error: --replay-failure cannot be combined with --script or --script-file");
        return ExitCode::from(2);
    }

    let stdout = std::io::stdout();
    let mut out = stdout.lock();

    if let Some(prop_name) = replay_failure {
        return sim::replay_failure(compiled, path, &prop_name, max_states, &mut out);
    }

    let mut sim = sim::Sim::new(compiled, &mut out);

    if let Some(script) = script {
        let cmds = sim::split_script(&script);
        let total = cmds.len();
        for (n, cmd) in cmds.iter().enumerate() {
            println_to(&mut sim, &format!("> {cmd}"));
            match sim.exec(cmd) {
                Ok(sim::Flow::Continue) => {}
                Ok(sim::Flow::Quit) => break,
                Err(e) => {
                    println_to(&mut sim, &format!("error: {e}"));
                    drop(sim);
                    eprintln!("sim script failed at command #{} (`{cmd}`): {e}", n + 1);
                    return ExitCode::from(1);
                }
            }
        }
        println_to(&mut sim, &format!("Script completed: {total} command(s) OK"));
        return ExitCode::SUCCESS;
    }

    let interactive = std::io::stdin().is_terminal();
    println_to(&mut sim, &format!("JaquayScript simulator — {path}. Type `help` for commands, `quit` to exit."));
    let _ = sim.exec("look");
    let stdin = std::io::stdin();
    let mut lines = stdin.lock().lines();
    loop {
        if interactive {
            let p = sim.prompt();
            print_prompt(&mut sim, &p);
        }
        let Some(Ok(line)) = lines.next() else { break };
        match sim.exec(line.trim()) {
            Ok(sim::Flow::Continue) => {}
            Ok(sim::Flow::Quit) => break,
            Err(e) => println_to(&mut sim, &format!("error: {e}")),
        }
    }
    ExitCode::SUCCESS
}

fn println_to(sim: &mut sim::Sim<'_>, s: &str) {
    sim.write_raw(&format!("{s}\n"));
}

fn print_prompt(sim: &mut sim::Sim<'_>, p: &str) {
    sim.write_raw(p);
    sim.flush();
}
