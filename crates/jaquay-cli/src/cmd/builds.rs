use crate::cmd::compile_cli_bool_expr;
use jaquay_checker::{
    BuildAuditConfig, BuildAuditReport, BuildCoverageVerdict, ChainVerdict, SymbolicConfig,
    audit_builds_explicit, audit_builds_symbolic,
};
use jaquay_ir::CompiledProgram;
use jaquay_lang::Program;
use std::process::ExitCode;

pub fn run_builds(
    ast: &Program,
    compiled: &CompiledProgram,
    path: &str,
    args: &[String],
) -> ExitCode {
    let mut max_states = 200_000usize;
    let mut max_bdd_nodes = 2_000_000usize;
    let mut symbolic = false;
    let mut json_out = false;
    let mut ending_raws: Vec<String> = Vec::new();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--symbolic" => symbolic = true,
            "--ending" => {
                i += 1;
                if let Some(s) = args.get(i) {
                    ending_raws.push(s.clone());
                } else {
                    eprintln!("error: --ending expects a boolean expression");
                    return ExitCode::from(2);
                }
            }
            "--max-states" => {
                i += 1;
                if let Some(n) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    max_states = n;
                } else {
                    eprintln!("error: --max-states expects an integer");
                    return ExitCode::from(2);
                }
            }
            "--max-bdd-nodes" => {
                i += 1;
                if let Some(n) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    max_bdd_nodes = n;
                } else {
                    eprintln!("error: --max-bdd-nodes expects an integer");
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
    let mut extra_endings = Vec::with_capacity(ending_raws.len());
    for raw_e in &ending_raws {
        match compile_cli_bool_expr(ast, "--ending", raw_e) {
            Ok(e) => extra_endings.push((format!("ending:{raw_e}"), e)),
            Err(msg) => {
                eprintln!("error: {msg}");
                return ExitCode::from(2);
            }
        }
    }
    let report = if symbolic {
        let scfg = SymbolicConfig {
            max_bdd_nodes,
            ..SymbolicConfig::default()
        };
        match audit_builds_symbolic(compiled, scfg, &extra_endings) {
            Ok(r) => r,
            Err(e) => {
                eprintln!("builds --symbolic error: {e}");
                return ExitCode::from(1);
            }
        }
    } else {
        audit_builds_explicit(
            compiled,
            BuildAuditConfig {
                max_states,
                extra_endings,
            },
        )
    };
    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("builds report serializes")
        );
    } else {
        print_builds_report(path, &report);
    }
    let has_findings = report.truncated
        || !report.unreachable_passives.is_empty()
        || !report.unreachable_antipassives.is_empty()
        || !report.unsatisfiable_chains.is_empty();
    if has_findings {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

fn print_builds_report(path: &str, report: &BuildAuditReport) {
    println!("=== JaquayScript Build-Coverage & Skill-Chain Audit: {path} ===");
    println!(
        "Backend: {} | Builds: {} | Truncated: {}",
        report.backend,
        report.builds.len(),
        report.truncated
    );
    for b in &report.builds {
        let trunc = if b.truncated { " [TRUNCATED]" } else { "" };
        println!(
            "\nBuild '{}' (init_states={}, reachable_states={}{trunc}):",
            b.name, b.initial_state_count, b.reachable_states
        );
        println!(
            "  Passives reached ({}): {}",
            b.reachable_passive_count,
            if b.reachable_passive_names.is_empty() {
                "(none)".to_string()
            } else {
                b.reachable_passive_names.join(", ")
            }
        );
        println!(
            "  Anti-passives reached ({}): {}",
            b.reachable_antipassive_count,
            if b.reachable_antipassive_names.is_empty() {
                "(none)".to_string()
            } else {
                b.reachable_antipassive_names.join(", ")
            }
        );
        if !b.endings.is_empty() {
            let parts: Vec<String> = b
                .endings
                .iter()
                .map(|e| {
                    let st = match e.verdict {
                        BuildCoverageVerdict::Reachable => "OK",
                        BuildCoverageVerdict::Unreachable => "UNREACHABLE",
                        BuildCoverageVerdict::BoundedUnknown => "BOUNDED_UNKNOWN",
                    };
                    format!("{}={st}", e.name)
                })
                .collect();
            println!("  Endings: {}", parts.join(", "));
        }
        for c in &b.chains {
            let badge = match c.verdict {
                ChainVerdict::Satisfiable => "SAT",
                ChainVerdict::Unsatisfiable => "UNSAT",
                ChainVerdict::BoundedUnknown => "BOUNDED_UNKNOWN",
            };
            println!("  Chain [{}] {}: {}", badge, c.chain_name, c.detail);
            if !c.witness_trace.is_empty() {
                println!("    witness: {}", c.witness_trace.join(" -> "));
            }
        }
    }
    if !report.unreachable_passives.is_empty() {
        println!(
            "\nUnreachable passives across ALL builds: {}",
            report.unreachable_passives.join(", ")
        );
    }
    if !report.unreachable_antipassives.is_empty() {
        println!(
            "Unreachable anti-passives across ALL builds: {}",
            report.unreachable_antipassives.join(", ")
        );
    }
    if !report.ending_parity_gaps.is_empty() {
        println!("\nEnding reachability parity gaps:");
        for g in &report.ending_parity_gaps {
            println!(
                "  {}: reachable in [{}], unreachable in [{}]",
                g.ending_name,
                g.reachable_in.join(", "),
                g.unreachable_in.join(", ")
            );
        }
    }
    if !report.unsatisfiable_chains.is_empty() {
        println!(
            "\nUnsatisfiable skill chains across ALL builds: {}",
            report.unsatisfiable_chains.join(", ")
        );
    }
}
