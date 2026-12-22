use crate::cmd::{compile_cli_bool_expr, format_trace_inline};
use jaquay_checker::{RunsConfig, RunsReport, audit_runs};
use jaquay_ir::{CompiledProgram, IrExpr, IrProperty};
use jaquay_lang::Program;
use std::process::ExitCode;

pub fn run_runs(
    ast: &Program,
    compiled: &CompiledProgram,
    path: &str,
    args: &[String],
) -> ExitCode {
    let mut max_states = 100_000usize;
    let mut targets_raw: Option<String> = None;
    let mut json_out = false;
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--targets" => {
                i += 1;
                let Some(t) = args.get(i) else {
                    eprintln!("error: --targets expects a comma-separated list of tags, reachable properties, or boolean expressions");
                    return ExitCode::from(2);
                };
                targets_raw = Some(t.clone());
            }
            "--max-states" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => max_states = n,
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

    let explicit_targets: Option<Vec<(String, IrExpr)>> = if let Some(raw) = targets_raw {
        let mut resolved = Vec::new();
        for item in raw.split(',').map(str::trim).filter(|s| !s.is_empty()) {
            if let Some(tag) = compiled.tags.iter().find(|t| t.name == item) {
                resolved.push((tag.name.clone(), tag.expr.clone()));
            } else if let Some(IrProperty::Reachable { name, expr }) =
                compiled.properties.iter().find(|p| {
                    matches!(p, IrProperty::Reachable { name, .. } if name == item)
                })
            {
                resolved.push((name.clone(), expr.clone()));
            } else {
                match compile_cli_bool_expr(ast, "--targets", item) {
                    Ok(expr) => resolved.push((item.to_string(), expr)),
                    Err(e) => {
                        eprintln!("error: {e}");
                        return ExitCode::from(2);
                    }
                }
            }
        }
        if resolved.is_empty() {
            eprintln!("error: --targets resolved to an empty target list");
            return ExitCode::from(2);
        }
        Some(resolved)
    } else {
        None
    };

    let report = match audit_runs(
        compiled,
        RunsConfig { max_states },
        explicit_targets.as_deref(),
    ) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(1);
        }
    };

    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("runs report serializes")
        );
    } else {
        print_runs_report(path, &report);
    }

    if report.overall_pass {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn print_runs_report(path: &str, r: &RunsReport) {
    println!("=== JaquayScript Minimum-Playthrough & Mutual-Exclusivity Analysis: {path} ===");
    println!(
        "States: {} | Truncated: {} | Reachable targets: {}/{}",
        r.states_explored,
        r.truncated,
        r.reachable_target_count,
        r.targets.len()
    );
    if r.truncated {
        println!(
            "  [BOUNDED_UNKNOWN] Exploration hit max_states; exclusivity and minimum run cover withheld fail-closed."
        );
        return;
    }

    if r.targets.is_empty() {
        println!();
        println!("Targets: none found (declare `tag`s, `reachable` properties, or pass `--targets`).");
        return;
    }

    if !r.unreachable_targets.is_empty() {
        println!();
        println!(
            "Unreachable targets ({}): {}",
            r.unreachable_targets.len(),
            r.unreachable_targets.join(", ")
        );
    }

    if !r.conflicts.is_empty() {
        println!();
        println!("Mutual-exclusivity conflict graph ({} edge(s)):", r.conflicts.len());
        for c in &r.conflicts {
            println!("  [EXCLUSIVE] {} <-> {}: {}", c.target_a, c.target_b, c.detail);
        }
    } else if r.reachable_target_count >= 2 {
        println!();
        println!("Mutual-exclusivity conflict graph: 0 conflicts (all reachable pairs are co-reachable).");
    }

    println!();
    match r.min_runs {
        Some(mr) => {
            let mode = if r.exact_cover { "exact" } else { "greedy upper bound" };
            println!(
                "Minimum playthroughs for 100% reachable coverage: {} ({mode}, conflict clique lower bound: {})",
                mr, r.clique_lower_bound
            );
            for run in &r.playthroughs {
                let rep = if run.trace_replayed { "verified" } else { "unverified" };
                println!(
                    "  Run #{} [{} target(s): {}] ({rep}): {}",
                    run.run_index,
                    run.covered_targets.len(),
                    run.covered_targets.join(", "),
                    format_trace_inline(&run.trace)
                );
            }
        }
        None => {
            println!("Minimum playthroughs: unknown (truncated)");
        }
    }
}
