use crate::cmd::format_trace_inline;
use jaquay_checker::{
    FailureClass, InvestigateConfig, InvestigateOverrides, InvestigateReport, audit_investigate,
};
use jaquay_ir::CompiledProgram;
use std::process::ExitCode;

fn parse_csv_list(raw: &str) -> Vec<String> {
    raw.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(ToOwned::to_owned)
        .collect()
}

pub fn run_investigate(compiled: &CompiledProgram, path: &str, args: &[String]) -> ExitCode {
    let mut max_states = 100_000usize;
    let mut min_paths = 2usize;
    let mut json_out = false;
    let mut clues_raw: Option<String> = None;
    let mut respawn_var: Option<String> = None;
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--min-paths" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => min_paths = n,
                    _ => {
                        eprintln!("error: --min-paths expects a positive integer (e.g. 2 or 3)");
                        return ExitCode::from(2);
                    }
                }
            }
            "--clues" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: --clues expects a comma-separated list of bool/set variables");
                    return ExitCode::from(2);
                };
                clues_raw = Some(v.clone());
            }
            "--respawn-var" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: --respawn-var expects an integer counter variable name");
                    return ExitCode::from(2);
                };
                respawn_var = Some(v.clone());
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

    let clues = if let Some(raw) = clues_raw {
        let list = parse_csv_list(&raw);
        if list.is_empty() {
            eprintln!("error: --clues resolved to an empty list");
            return ExitCode::from(2);
        }
        Some(list)
    } else {
        None
    };

    let overrides = InvestigateOverrides { clues, respawn_var };
    let report = match audit_investigate(
        compiled,
        InvestigateConfig {
            max_states,
            min_paths,
        },
        &overrides,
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
            serde_json::to_string_pretty(&report).expect("investigate report serializes")
        );
    } else {
        print_investigate_report(path, &report);
    }

    if report.overall_pass {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn print_investigate_report(path: &str, r: &InvestigateReport) {
    println!("=== JaquayScript Investigation & Failure-Forward Audit: {path} ===");
    println!(
        "States: {} | Truncated: {} | Min paths: {}",
        r.states_explored, r.truncated, r.min_paths
    );
    if r.truncated {
        println!(
            "  [BOUNDED_UNKNOWN] Exploration hit max_states; investigation verdict withheld fail-closed."
        );
        return;
    }

    println!();
    if r.failure_checks.is_empty() {
        println!("Failure-forward check audit: no inline checks or host-action fail arms found.");
    } else {
        println!("Failure-forward check audit ({}):", r.failure_checks.len());
        for f in &r.failure_checks {
            let badge = match f.classification {
                FailureClass::Substantive => "SUBSTANTIVE",
                FailureClass::PureStall => "PURE_STALL",
                FailureClass::TerminalUncaught => "TERMINAL_UNCAUGHT",
                FailureClass::Unreachable => "UNREACHABLE",
            };
            println!(
                "  [{badge}] {} ({}, {}) — {}",
                f.name, f.source_kind, f.location, f.detail
            );
            if !f.witness_trace.is_empty()
                && matches!(
                    f.classification,
                    FailureClass::PureStall | FailureClass::TerminalUncaught
                )
            {
                let rep = if f.trace_replayed { "verified" } else { "unverified" };
                println!(
                    "    Witness ({rep}): {}",
                    format_trace_inline(&f.witness_trace)
                );
            }
        }
    }

    if let Some(resp) = &r.respawn_audit {
        println!();
        let badge = if resp.inescapable_loop || resp.locks_out_main_goal {
            "FAIL"
        } else {
            "OK"
        };
        println!("Non-terminal death/respawn audit: [{badge}] {}", resp.detail);
        if !resp.witness_trace.is_empty() && (resp.inescapable_loop || resp.locks_out_main_goal) {
            let rep = if resp.trace_replayed { "verified" } else { "unverified" };
            println!(
                "  Witness ({rep}): {}",
                format_trace_inline(&resp.witness_trace)
            );
        }
    }

    println!();
    if r.orphan_clues.is_empty() {
        println!("Orphan clues: 0 found.");
    } else {
        println!("Orphan clues ({}):", r.orphan_clues.len());
        for c in &r.orphan_clues {
            println!("  [ORPHAN_CLUE] {} — {}", c.clue, c.detail);
        }
    }

    println!();
    if r.gate_redundancy.is_empty() {
        println!("Rule-of-Three gate redundancy: no guarded gates audited.");
    } else {
        println!(
            "Rule-of-Three gate redundancy ({} gate(s), min_paths={}):",
            r.gate_redundancy.len(),
            r.min_paths
        );
        for g in &r.gate_redundancy {
            let badge = if g.below_threshold { "BOTTLENECK" } else { "OK" };
            println!(
                "  [{badge}] {} ({} live path(s)) — {}",
                g.gate, g.independent_paths, g.detail
            );
            if !g.dead_disjuncts.is_empty() {
                println!("    Dead/unreachable disjunct(s): {}", g.dead_disjuncts.join("; "));
            }
        }
    }

    println!();
    if r.premature_consumptions.is_empty() {
        println!("Premature-consumption traps: 0 found.");
    } else {
        println!(
            "Premature-consumption traps ({}):",
            r.premature_consumptions.len()
        );
        for p in &r.premature_consumptions {
            let rep = if p.trace_replayed { "verified" } else { "unverified" };
            println!("  [PREMATURE_LOSS] {} ({rep})", p.detail);
            println!("    Witness: {}", format_trace_inline(&p.witness_trace));
        }
    }

    println!();
    let verdict = if r.overall_pass { "PASS" } else { "FAIL" };
    println!("Overall investigation audit: [{verdict}]");
}
