use crate::cmd::format_trace_inline;
use jaquay_checker::{
    BudgetConfig, BudgetReport, PolicyKind, ThresholdDirection, ThresholdStatus, audit_budget,
};
use jaquay_ir::CompiledProgram;
use std::process::ExitCode;

pub fn run_budget(compiled: &CompiledProgram, path: &str, args: &[String]) -> ExitCode {
    let mut max_states = 100_000usize;
    let mut epsilon = 1e-9f64;
    let mut policy = PolicyKind::Uniform;
    let mut axes_raw: Option<String> = None;
    let mut strict = false;
    let mut json_out = false;
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--strict" => strict = true,
            "--axes" => {
                i += 1;
                let Some(a) = args.get(i) else {
                    eprintln!("error: --axes expects a comma-separated list of 1..3 bounded int variables");
                    return ExitCode::from(2);
                };
                axes_raw = Some(a.clone());
            }
            "--policy" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()) {
                    Some("uniform") => policy = PolicyKind::Uniform,
                    Some("no-backtrack") | Some("uniform_no_backtrack") => {
                        policy = PolicyKind::UniformNoBacktrack;
                    }
                    other => {
                        eprintln!(
                            "error: unknown --policy {:?} (expected `uniform` or `no-backtrack`)",
                            other
                        );
                        return ExitCode::from(2);
                    }
                }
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
            "--eps" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    Some(e) if e > 0.0 && e < 1.0 => epsilon = e,
                    _ => {
                        eprintln!("error: --eps expects a float in (0, 1)");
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

    let explicit_axes: Option<Vec<String>> = axes_raw.map(|raw| {
        raw.split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect()
    });

    let cfg = BudgetConfig {
        max_states,
        policy,
        epsilon,
        ..BudgetConfig::default()
    };

    let report = match audit_budget(compiled, cfg, explicit_axes.as_deref()) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(2);
        }
    };

    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("budget report serializes")
        );
    } else {
        print_budget_report(path, &report, strict);
    }

    let passed = if strict {
        report.strict_pass
    } else {
        report.overall_pass
    };
    if passed {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn print_budget_report(path: &str, r: &BudgetReport, strict: bool) {
    println!("=== JaquayScript Threshold-Accrual Budget & Alignment Plane Audit: {path} ===");
    println!(
        "States: {} | Policy: {} | Truncated: {}",
        r.states_explored,
        r.policy.as_str(),
        r.truncated
    );
    if r.truncated {
        println!(
            "  [BOUNDED_UNKNOWN] Exploration hit max_states; unreachable claims degraded fail-closed."
        );
    }

    if r.counters.is_empty() {
        println!();
        println!("Audited accrual counters: none (no earned bounded-int thresholds found).");
    } else {
        println!();
        println!("Accrual counters & threshold slack ({}):", r.counters.len());
        for c in &r.counters {
            println!(
                "  `{}` (domain {}..={}, init={}, reachable=[{}, {}], inc_sources={}, dec_sources={}, missable={}):",
                c.var_name,
                c.domain_lo,
                c.domain_hi,
                c.init_value,
                c.min_reachable,
                c.max_reachable,
                c.increment_sources.len(),
                c.decrement_sources.len(),
                c.missable_sources.len(),
            );
            if !c.missable_sources.is_empty() {
                println!("    missable sources: {}", c.missable_sources.join(", "));
            }
            for t in &c.thresholds {
                let op = match t.direction {
                    ThresholdDirection::AtLeast => ">=",
                    ThresholdDirection::AtMost => "<=",
                };
                let badge = match t.status {
                    ThresholdStatus::Healthy => "[OK]",
                    ThresholdStatus::ZeroSlack => "[ZERO-SLACK]",
                    ThresholdStatus::Unreachable => "[UNREACHABLE]",
                    ThresholdStatus::BoundedUnknown => "[UNKNOWN]",
                };
                let mass = match t.policy_mass {
                    Some(p) => format!("P={:6.2}%", p.mid() * 100.0),
                    None => "P=n/a".into(),
                };
                println!(
                    "    {badge} {op} {} | slack={:+} | {mass} | sites: {}",
                    t.threshold,
                    t.slack,
                    t.consumer_sites.join(", ")
                );
            }
        }
    }

    if !r.spread_starvation.is_empty() {
        println!();
        println!("Spread-starvation traps ({}):", r.spread_starvation.len());
        for trap in &r.spread_starvation {
            println!("  [WARN] {}", trap.detail);
            if !trap.witness_trace.is_empty() {
                println!("    witness: {}", format_trace_inline(&trap.witness_trace));
            }
        }
    }

    if !r.decay_resets.is_empty() {
        println!();
        println!("Decay / reset transitions ({}):", r.decay_resets.len());
        for dr in &r.decay_resets {
            let sev = if dr.fatal { "FATAL" } else { "WARN" };
            println!("  [{sev}] {}", dr.detail);
            if !dr.witness_trace.is_empty() {
                println!("    witness: {}", format_trace_inline(&dr.witness_trace));
            }
        }
    }

    if !r.axis_planes.is_empty() {
        println!();
        for plane in &r.axis_planes {
            let mode = if plane.explicit { "explicit" } else { "auto-detected" };
            println!(
                "Multi-axis plane ({mode}) [{}]: {}/{} cells reachable",
                plane.axes.join(" x "),
                plane.reachable_cells,
                plane.total_cells
            );
            for cell in &plane.cells {
                let badge = if cell.reachable { "[REACHABLE]" } else { "[UNREACHABLE]" };
                let mass = match cell.policy_mass {
                    Some(p) => format!("P={:6.2}%", p.mid() * 100.0),
                    None => "P=n/a".into(),
                };
                println!(
                    "  {badge} {} | states={} | {mass}",
                    cell.cell_label, cell.reachable_states
                );
            }
        }
    }

    let passed = if strict { r.strict_pass } else { r.overall_pass };
    println!();
    println!(
        "Overall budget audit{}: {}",
        if strict { " (strict)" } else { "" },
        if passed { "PASS" } else { "FAIL" }
    );
}
