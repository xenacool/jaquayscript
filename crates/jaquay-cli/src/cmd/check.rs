use crate::cmd::{print_property, write_cert_bundle};
use jaquay_checker::{
    AStarConfig, CheckConfig, CheckOptions, ClockAuditReport, FailsafeActorStatus,
    FailsafeAuditReport, FuzzConfig, PhaseAuditReport, SliceReport, SymbolicConfig,
    TopologyLintSeverity, Verdict, ZoneDiversityReport, audit_clocks_explicit,
    audit_clocks_symbolic, audit_failsafes_explicit, audit_failsafes_symbolic,
    audit_phases_explicit, audit_phases_symbolic, check_all_slices, check_program_guided,
    check_program_slice, check_program_symbolic, check_program_with_fuzz,
    check_program_with_options, check_zones, emit_check_certificates, lint_zone_diversity,
};
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::parse_program_file;
use std::path::Path;
use std::process::ExitCode;

pub fn run_check(compiled: &CompiledProgram, path: &str, args: &[String]) -> ExitCode {
    let mut max_states = 100_000usize;
    let mut max_bdd_nodes = SymbolicConfig::default().max_bdd_nodes;
    let mut fuzz_steps: Option<usize> = None;
    let mut use_por = false;
    let mut use_symmetry = true;
    let mut use_symbolic = false;
    let mut use_guided = false;
    let mut audit_failsafes = false;
    let mut audit_phases = false;
    let mut audit_clocks = false;
    let mut slice_name: Option<String> = None;
    let mut all_slices = false;
    let mut astar_weight = 1u32;
    let mut emit_cert_path: Option<String> = None;
    let mut json_out = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--por" => use_por = true,
            "--no-symmetry" => use_symmetry = false,
            "--symbolic" => use_symbolic = true,
            "--guided" => use_guided = true,
            "--audit-failsafes" => audit_failsafes = true,
            "--audit-phases" => audit_phases = true,
            "--audit-clocks" => audit_clocks = true,
            "--all-slices" => all_slices = true,
            "--slice" => {
                i += 1;
                if let Some(s) = args.get(i) {
                    slice_name = Some(s.clone());
                } else {
                    eprintln!("error: --slice expects a slice name");
                    return ExitCode::from(2);
                }
            }
            "--astar-weight" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<u32>().ok()) {
                    Some(v) if v >= 1 => astar_weight = v,
                    _ => {
                        eprintln!("error: --astar-weight expects an integer >= 1");
                        return ExitCode::from(2);
                    }
                }
            }
            "--max-states" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse().ok()) {
                    max_states = v;
                } else {
                    eprintln!("error: --max-states expects an integer");
                    return ExitCode::from(2);
                }
            }
            "--max-bdd-nodes" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse().ok()) {
                    max_bdd_nodes = v;
                } else {
                    eprintln!("error: --max-bdd-nodes expects an integer");
                    return ExitCode::from(2);
                }
            }
            "--fuzz-on-bounded" => {
                i += 1;
                if let Some(v) = args.get(i).and_then(|s| s.parse().ok()) {
                    fuzz_steps = Some(v);
                } else {
                    eprintln!("error: --fuzz-on-bounded expects an integer step budget");
                    return ExitCode::from(2);
                }
            }
            "--emit-cert" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    emit_cert_path = Some(p.clone());
                } else {
                    eprintln!("error: --emit-cert expects an output file path");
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

    if audit_failsafes {
        let report = if use_symbolic {
            audit_failsafes_symbolic(
                compiled,
                SymbolicConfig {
                    max_bdd_nodes,
                    ..SymbolicConfig::default()
                },
            )
        } else {
            audit_failsafes_explicit(
                compiled,
                CheckOptions {
                    max_states,
                    use_symmetry,
                    use_por,
                },
            )
        };
        if json_out {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("failsafe audit serializes")
            );
        } else {
            print_failsafe_audit_report(path, &report);
        }
        return if report.overall_pass {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    if audit_clocks {
        let explicit_opts = CheckOptions {
            max_states,
            use_symmetry,
            use_por,
        };
        let report = if use_symbolic {
            audit_clocks_symbolic(
                compiled,
                SymbolicConfig {
                    max_bdd_nodes,
                    ..SymbolicConfig::default()
                },
                explicit_opts,
            )
        } else {
            audit_clocks_explicit(compiled, explicit_opts)
        };
        if json_out {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("clock audit serializes")
            );
        } else {
            print_clock_audit_report(path, &report);
        }
        return if report.overall_pass {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    if audit_phases {
        let explicit_opts = CheckOptions {
            max_states,
            use_symmetry,
            use_por,
        };
        let report = if use_symbolic {
            audit_phases_symbolic(
                compiled,
                SymbolicConfig {
                    max_bdd_nodes,
                    ..SymbolicConfig::default()
                },
                explicit_opts,
            )
        } else {
            audit_phases_explicit(compiled, explicit_opts)
        };
        if json_out {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("phase audit serializes")
            );
        } else {
            print_phase_audit_report(path, &report);
        }
        return if report.overall_pass {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    if audit_clocks {
        let explicit_opts = CheckOptions {
            max_states,
            use_symmetry,
            use_por,
        };
        let report = if use_symbolic {
            audit_clocks_symbolic(
                compiled,
                SymbolicConfig {
                    max_bdd_nodes,
                    ..SymbolicConfig::default()
                },
                explicit_opts,
            )
        } else {
            audit_clocks_explicit(compiled, explicit_opts)
        };
        if json_out {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("clock audit serializes")
            );
        } else {
            print_clock_audit_report(path, &report);
        }
        return if report.overall_pass {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    if all_slices || slice_name.is_some() {
        let opts = CheckOptions {
            max_states,
            use_symmetry,
            use_por,
        };
        if all_slices {
            match check_all_slices(compiled, opts) {
                Ok(reports) => {
                    if json_out {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&reports)
                                .expect("slice reports serialize")
                        );
                    } else if reports.is_empty() {
                        println!("No `slice` declarations found in '{path}'.");
                    } else {
                        for r in &reports {
                            print_slice_report(path, r);
                        }
                    }
                    let all_ok = !reports.is_empty() && reports.iter().all(|r| r.overall_pass);
                    return if all_ok {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::from(1)
                    };
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(1);
                }
            }
        } else if let Some(sname) = slice_name {
            match check_program_slice(compiled, &sname, opts) {
                Ok(report) => {
                    if json_out {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&report)
                                .expect("slice report serializes")
                        );
                    } else {
                        print_slice_report(path, &report);
                    }
                    return if report.overall_pass {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::from(1)
                    };
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(1);
                }
            }
        }
    }

    if use_guided {
        let report = check_program_guided(
            compiled,
            AStarConfig {
                max_states,
                weight: astar_weight,
            },
        );
        if json_out {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("guided report serializes")
            );
        } else {
            println!("=== JaquayScript A*-Guided Report (w={astar_weight}): {path} ===");
            println!(
                "Peak states discovered: {}, transitions: {} (max_states: {}, truncated: {})",
                report.states_explored,
                report.transitions_explored,
                report.max_states,
                report.truncated
            );
            println!();
            for prop in &report.properties {
                print_property(prop);
            }
            println!();
            if report.overall_pass {
                println!("OVERALL VERDICT: [PASS] All guided reachability/invariant properties verified.");
            } else if report.truncated {
                println!("OVERALL VERDICT: [BOUNDED/UNKNOWN] One or more properties were truncated or require exhaustive checking.");
            } else {
                println!("OVERALL VERDICT: [FAIL] One or more properties failed.");
            }
        }
        return if report.overall_pass {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    if audit_clocks {
        let explicit_opts = CheckOptions {
            max_states,
            use_symmetry,
            use_por,
        };
        let report = if use_symbolic {
            audit_clocks_symbolic(
                compiled,
                SymbolicConfig {
                    max_bdd_nodes,
                    ..SymbolicConfig::default()
                },
                explicit_opts,
            )
        } else {
            audit_clocks_explicit(compiled, explicit_opts)
        };
        if json_out {
            println!(
                "{}",
                serde_json::to_string_pretty(&report).expect("clock audit serializes")
            );
        } else {
            print_clock_audit_report(path, &report);
        }
        return if report.overall_pass {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    if use_symbolic {
        let sym_cfg = SymbolicConfig {
            max_bdd_nodes,
            ..SymbolicConfig::default()
        };
        match check_program_symbolic(compiled, sym_cfg) {
            Ok(report) => {
                if json_out {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&report)
                            .expect("symbolic report serializes")
                    );
                } else {
                    println!("=== JaquayScript Symbolic ROBBD Verification Report: {path} ===");
                    let count_str = match report.reachable_states_exact {
                        Some(exact) => format!("{exact}"),
                        None => format!("{:.3e}", report.reachable_states_approx),
                    };
                    println!(
                        "Symbolic space: {count_str} reachable states ({} state bits, diameter {}, {} BDD nodes, {} transition partitions)",
                        report.state_bits,
                        report.reachability_diameter,
                        report.bdd_nodes_allocated,
                        report.transition_partitions
                    );
                    if !report.assumptions.is_empty() {
                        println!("Assumptions ({}):", report.assumptions.len());
                        for a in &report.assumptions {
                            println!("  [ASSUME] {a}");
                        }
                    } else {
                        println!("Assumptions: none (0 `assume` statements)");
                    }
                    println!();
                    for err in &report.runtime_errors {
                        print_property(err);
                    }
                    for prop in &report.properties {
                        print_property(prop);
                    }
                    if !report.unreachable_match_arms.is_empty() {
                        println!(
                            "[WARN] Unreachable match arms ({}): {} (dead content; diagnostic only)",
                            report.unreachable_match_arms.len(),
                            report.unreachable_match_arms.join(", ")
                        );
                    }
                    if !report.convergence_audits.is_empty() {
                        println!("Convergence audits:");
                        for a in &report.convergence_audits {
                            println!(
                                "  [AUDIT] {} ({}) — {} distinct reachable outcome(s)",
                                a.property_name, a.kind, a.distinct_outcomes
                            );
                        }
                    }
                    println!();
                    if report.overall_pass {
                        println!("OVERALL VERDICT: [PASS] All symbolic contracts, invariants, and CTL/anti-softlock properties verified.");
                    } else if report.runtime_errors.is_empty()
                        && report
                            .properties
                            .iter()
                            .all(|p| matches!(p.verdict, Verdict::Pass | Verdict::UnsupportedInSymbolic))
                    {
                        println!("OVERALL VERDICT: [PARTIAL/UNSUPPORTED] All supported symbolic properties passed, but one or more properties (e.g. Fair-LTL) require explicit or NuXmv verification.");
                    } else {
                        println!("OVERALL VERDICT: [FAIL] One or more properties failed symbolic verification.");
                    }
                }
                return if report.overall_pass {
                    ExitCode::SUCCESS
                } else {
                    ExitCode::from(1)
                };
            }
            Err(e) => {
                if json_out {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&e).expect("symbolic error serializes")
                    );
                } else {
                    eprintln!("error: {e}");
                }
                return ExitCode::from(1);
            }
        }
    }

    let report = if let Some(max_steps) = fuzz_steps {
        let fuzz_cfg = FuzzConfig {
            max_steps,
            ..FuzzConfig::default()
        };
        check_program_with_fuzz(compiled, CheckConfig { max_states }, Some(fuzz_cfg))
    } else {
        check_program_with_options(
            compiled,
            CheckOptions {
                max_states,
                use_symmetry,
                use_por,
            },
        )
    };
    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("report serializes")
        );
    } else {
        println!("=== JaquayScript Verification Report: {path} ===");
        println!(
            "State space: {} reachable states, {} transitions (max_states: {}, truncated: {})",
            report.states_explored,
            report.transitions_explored,
            report.max_states,
            report.truncated
        );
        if !report.assumptions.is_empty() {
            println!("Assumptions ({}):", report.assumptions.len());
            for a in &report.assumptions {
                println!("  [ASSUME] {a}");
            }
        } else {
            println!("Assumptions: none (0 `assume` statements)");
        }
        println!();

        for err in &report.runtime_errors {
            print_property(err);
        }
        for prop in &report.properties {
            print_property(prop);
        }
        if report.unreachable_nodes.is_empty() {
            println!("[INFO] Dialogue coverage: every dialogue node is reachable");
        } else {
            println!(
                "[WARN] Unreachable dialogue nodes ({}): {} (dead content; diagnostic only)",
                report.unreachable_nodes.len(),
                report.unreachable_nodes.join(", ")
            );
        }
        if report.unreachable_actions.is_empty() {
            println!("[INFO] Action coverage: every action/branch is reachable");
        } else {
            println!(
                "[WARN] Unreachable actions ({}): {} (dead content; diagnostic only)",
                report.unreachable_actions.len(),
                report.unreachable_actions.join(", ")
            );
        }
        if report.unreachable_choices.is_empty() {
            println!("[INFO] Choice coverage: every dialogue choice is reachable");
        } else {
            println!(
                "[WARN] Unreachable dialogue choices ({}): {} (dead content; diagnostic only)",
                report.unreachable_choices.len(),
                report.unreachable_choices.join(", ")
            );
        }
        if !report.unreachable_match_arms.is_empty() {
            println!(
                "[WARN] Unreachable match arms ({}): {} (dead content; diagnostic only)",
                report.unreachable_match_arms.len(),
                report.unreachable_match_arms.join(", ")
            );
        }
        if !report.convergence_audits.is_empty() {
            println!("Convergence audits:");
            for a in &report.convergence_audits {
                println!(
                    "  [AUDIT] {} ({}) — {} distinct reachable outcome(s)",
                    a.property_name, a.kind, a.distinct_outcomes
                );
            }
        }
        println!();
        if report.overall_pass {
            println!("OVERALL VERDICT: [PASS] All contracts, invariants, CTL/anti-softlock, and temporal properties verified.");
        } else {
            println!("OVERALL VERDICT: [FAIL] One or more properties failed or exploration was bounded.");
        }
    }

    if let Some(ref cert_path) = emit_cert_path {
        let cert_opts = CheckOptions {
            max_states,
            use_symmetry,
            use_por,
        };
        match emit_check_certificates(compiled, cert_opts) {
            Ok(bundle) => {
                if let Err(e) = write_cert_bundle(cert_path, &bundle) {
                    eprintln!("error writing certificate bundle '{cert_path}': {e}");
                    return ExitCode::from(1);
                }
                if !json_out {
                    println!(
                        "[CERT] Wrote {} proof-carrying certificate(s) to '{cert_path}' (verify with `jaquay verify-cert {cert_path}`).",
                        bundle.certificates.len()
                    );
                }
            }
            Err(e) => {
                eprintln!("error emitting certificates: {e}");
                return ExitCode::from(1);
            }
        }
    }

    if report.overall_pass {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

pub fn run_check_zones(rest: &[String]) -> ExitCode {
    let mut files = Vec::new();
    let mut max_states = 100_000usize;
    let mut json_out = false;
    let mut lint_diversity = false;
    let mut strict = false;
    let mut similarity_threshold = 0.90f64;
    let mut i = 0;
    while i < rest.len() {
        match rest[i].as_str() {
            "--json" => json_out = true,
            "--lint-diversity" => lint_diversity = true,
            "--strict" => strict = true,
            "--similarity-threshold" => {
                i += 1;
                match rest.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    Some(v) if (0.0..=1.0).contains(&v) => similarity_threshold = v,
                    _ => {
                        eprintln!("error: --similarity-threshold expects a float in [0.0, 1.0]");
                        return ExitCode::from(2);
                    }
                }
            }
            "--max-states" => {
                i += 1;
                if let Some(v) = rest.get(i).and_then(|s| s.parse().ok()) {
                    max_states = v;
                } else {
                    eprintln!("error: --max-states expects an integer");
                    return ExitCode::from(2);
                }
            }
            flag if flag.starts_with("--") => {
                eprintln!("error: unknown flag '{flag}'");
                return ExitCode::from(2);
            }
            path => files.push(path.to_string()),
        }
        i += 1;
    }
    if files.is_empty() {
        eprintln!("error: check-zones expects one or more .jaq zone files");
        return ExitCode::from(2);
    }

    let mut compiled_zones = Vec::with_capacity(files.len());
    for path in &files {
        let ast = match parse_program_file(Path::new(path)) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("parse error in '{path}': {e}");
                return ExitCode::from(1);
            }
        };
        let compiled = match compile_program(&ast) {
            Ok(c) => c,
            Err(e) => {
                eprintln!("compile error in '{path}': {e}");
                return ExitCode::from(1);
            }
        };
        compiled_zones.push(compiled);
    }

    if lint_diversity {
        let named: Vec<(String, &CompiledProgram)> = files
            .iter()
            .zip(compiled_zones.iter())
            .map(|(p, c)| {
                let zname = c
                    .zone_contract
                    .as_ref()
                    .map(|z| z.name.clone())
                    .unwrap_or_else(|| p.clone());
                (zname, c)
            })
            .collect();
        let pairs_in: Vec<(&str, &CompiledProgram)> =
            named.iter().map(|(n, c)| (n.as_str(), *c)).collect();
        let div = lint_zone_diversity(&pairs_in, similarity_threshold);
        if json_out {
            println!(
                "{}",
                serde_json::to_string_pretty(&div).expect("zone diversity report serializes")
            );
        } else {
            print_zone_diversity_report(&div, strict);
        }
        let passed = if strict {
            div.strict_pass
        } else {
            div.overall_pass
        };
        return if passed {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        };
    }

    let report = check_zones(&compiled_zones, CheckConfig { max_states });
    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("compositional report serializes")
        );
    } else {
        println!("=== JaquayScript Compositional Assume-Guarantee Zone Report ===");
        println!(
            "DAG acyclic: {} | Topological order: {}",
            report.acyclic,
            report.topological_order.join(" -> ")
        );
        println!(
            "Additive states explored: {} (vs. estimated monolithic product: {})",
            report.total_additive_states, report.estimated_monolithic_product_states
        );
        for err in &report.errors {
            println!("  [ERROR] {err}");
        }
        println!();
        for z in &report.zones {
            let tag = if z.zone_pass { "PASS" } else { "FAIL" };
            println!(
                "[{tag}] Zone {} — {} states, {} transitions, {} entry root(s), {} exit state(s) | exit guarantee: {}",
                z.zone_name,
                z.report.states_explored,
                z.report.transitions_explored,
                z.entry_states_count,
                z.exit_states_count,
                z.exit_guarantee_detail
            );
        }
        for l in &report.links {
            let tag = if l.passed { "PASS" } else { "FAIL" };
            println!(
                "[{tag}] Link {} -> {}: {}",
                l.from_zone, l.to_zone, l.detail
            );
        }
        println!();
        if report.overall_pass {
            println!("OVERALL COMPOSITIONAL VERDICT: [PASS] All zones and assume-guarantee links discharged.");
        } else {
            println!("OVERALL COMPOSITIONAL VERDICT: [FAIL] One or more zones or assume-guarantee links failed.");
        }
    }

    if report.overall_pass {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn print_zone_diversity_report(r: &ZoneDiversityReport, strict: bool) {
    println!("=== JaquayScript Cross-Zone Dungeon Diversity & Template-Cloning Audit ===");
    println!(
        "Zones compared: {} | Similarity warning threshold: {:.0}%",
        r.zones.len(),
        r.similarity_threshold * 100.0
    );
    println!();
    for z in &r.zones {
        println!(
            "  Zone '{}': V={}, E_undir={}, cycle_rank={}, cyclomatic={}, gated={}, one_way={}",
            z.zone_name,
            z.num_regions,
            z.num_undirected_edges,
            z.cycle_rank,
            z.cyclomatic_complexity,
            z.num_gated_edges,
            z.num_one_way_edges
        );
    }
    if !r.pairs.is_empty() {
        println!();
        println!("Pairwise structural comparisons:");
        for p in &r.pairs {
            let badge = match p.severity {
                Some(TopologyLintSeverity::Error) => "[CLONE/ISO]",
                Some(TopologyLintSeverity::Warning) => "[SIMILAR]",
                None => "[DISTINCT]",
            };
            println!(
                "  {badge} '{}' vs '{}': isomorphic={}, similarity={:.1}% — {}",
                p.zone_a,
                p.zone_b,
                p.isomorphic,
                p.similarity * 100.0,
                p.detail
            );
        }
    }
    let passed = if strict { r.strict_pass } else { r.overall_pass };
    println!();
    println!(
        "Overall zone diversity lint{}: {}",
        if strict { " (strict)" } else { "" },
        if passed { "PASS" } else { "FAIL" }
    );
}

fn print_slice_report(path: &str, r: &SliceReport) {
    println!("=== JaquayScript Sound Slice Report '{}': {path} ===", r.slice_name);
    println!(
        "Abstracted vars ({}): {}",
        r.abstracted_vars.len(),
        if r.abstracted_vars.is_empty() {
            "<none>".to_string()
        } else {
            r.abstracted_vars.join(", ")
        }
    );
    println!(
        "Retained vars ({}): {}",
        r.retained_vars.len(),
        r.retained_vars.join(", ")
    );
    println!(
        "Projected state space: {} states, {} transitions (max_states: {}, truncated: {})",
        r.states_explored, r.transitions_explored, r.max_states, r.truncated
    );
    if !r.over_approximations.is_empty() {
        println!("Over-approximations ({}):", r.over_approximations.len());
        for o in &r.over_approximations {
            println!("  [OVER-APPROX] {o}");
        }
    }
    if !r.skipped_assertions.is_empty() {
        println!("Skipped assertions ({}):", r.skipped_assertions.len());
        for s in &r.skipped_assertions {
            println!("  [SKIP-ASSERT] {s}");
        }
    }
    println!();
    for err in &r.runtime_errors {
        print_property(err);
    }
    for sp in &r.properties {
        print_property(&sp.report);
    }
    println!();
    if r.overall_pass {
        println!(
            "SLICE '{}' VERDICT: [PASS] {}/{} slice-preserved properties verified ({} unsupported/skipped in slice).",
            r.slice_name, r.checked_count, r.checked_count, r.unsupported_count
        );
    } else {
        println!(
            "SLICE '{}' VERDICT: [FAIL] One or more slice-preserved properties failed or truncated.",
            r.slice_name
        );
    }
    println!();
}

fn print_failsafe_audit_report(path: &str, report: &FailsafeAuditReport) {
    let engine = if report.symbolic { "symbolic ROBBD" } else { "explicit" };
    println!(
        "=== JaquayScript Killable-NPC Failsafe Audit ({engine}): {path} ==="
    );
    if report.properties.is_empty() {
        println!("No `failsafe_completable` (or auditable `no_softlock` + mortal `actor`) properties found.");
        return;
    }
    for prop in &report.properties {
        let badge = match prop.verdict {
            Verdict::Pass => "PASS",
            Verdict::Fail => "FAIL",
            Verdict::BoundedUnknown => "BOUNDED_UNKNOWN",
            Verdict::UnsupportedInSlice => "UNSUPPORTED_IN_SLICE",
            Verdict::UnsupportedInSymbolic => "UNSUPPORTED_IN_SYMBOLIC",
        };
        let src = if prop.synthesized_from_no_softlock {
            " (from no_softlock)"
        } else {
            ""
        };
        println!("\n[{badge}] {}{src}", prop.name);
        for f in &prop.findings {
            let f_badge = match f.status {
                FailsafeActorStatus::Safe => "SAFE",
                FailsafeActorStatus::SinglePointOfFailure => "SPOF",
                FailsafeActorStatus::BoundedUnknown => "UNKNOWN",
            };
            println!("  [{f_badge}] {}: {}", f.actor, f.detail);
            if !f.counterexample.is_empty() {
                let steps: Vec<String> = f
                    .counterexample
                    .iter()
                    .map(|s| s.action.clone())
                    .collect();
                let verified = if f.trace_replayed { "verified" } else { "unverified" };
                println!("      counterexample ({verified}): {}", steps.join(" -> "));
            }
        }
    }
    println!(
        "\nOverall failsafe audit: {}",
        if report.overall_pass { "PASS" } else { "FAIL" }
    );
}

fn print_phase_audit_report(path: &str, report: &PhaseAuditReport) {
    let engine = if report.symbolic { "symbolic ROBBD + explicit deltas" } else { "explicit" };
    println!("=== JaquayScript World-Phase & Missable Audit ({engine}): {path} ===");
    println!(
        "States explored: {} | Truncated: {}",
        report.states_explored, report.truncated
    );
    if !report.phase_mutations.is_empty() {
        println!("\nWorld-phase cascades:");
        for pa in &report.phase_mutations {
            let mono = if !pa.monotonic_declared {
                "non-monotonic"
            } else if pa.monotonic_pass {
                "MONOTONIC PASS"
            } else {
                "MONOTONIC FAIL"
            };
            println!("  phase `{}` [{mono}]:", pa.var_name);
            for b in &pa.bands {
                println!("    band {:<16} ({}..={}): {} states", b.label, b.lo, b.hi, b.reachable_states);
            }
            for bd in &pa.boundaries {
                let cos = if bd.cosmetic_only { " [COSMETIC-ONLY]" } else { "" };
                println!(
                    "    {} -> {}: nav +{} -{}, regions +{} -{}, nodes +{} -{}, actors {}{cos}",
                    bd.from_band,
                    bd.to_band,
                    bd.nav_edges_opened.len(),
                    bd.nav_edges_closed.len(),
                    bd.regions_gained.len(),
                    bd.regions_lost.len(),
                    bd.nodes_opened.len(),
                    bd.nodes_closed.len(),
                    bd.actors_changed.len(),
                );
            }
        }
    }
    if !report.missable_contracts.is_empty() {
        println!("\nDeclared missable_after contracts:");
        for m in &report.missable_contracts {
            let badge = match m.verdict {
                Verdict::Pass => "PASS",
                Verdict::Fail => "FAIL",
                Verdict::BoundedUnknown => "BOUNDED_UNKNOWN",
                Verdict::UnsupportedInSlice => "UNSUPPORTED_IN_SLICE",
                Verdict::UnsupportedInSymbolic => "UNSUPPORTED_IN_SYMBOLIC",
            };
            println!("  [{badge}] {}: {}", m.name, m.detail);
        }
    }
    if !report.unannotated_lockouts.is_empty() {
        println!("\nUnannotated accidental-missable dialogue nodes:");
        for u in &report.unannotated_lockouts {
            println!("  [LOCKOUT] {}: {}", u.node, u.detail);
            if !u.counterexample.is_empty() {
                let steps: Vec<&str> = u.counterexample.iter().map(|s| s.action.as_str()).collect();
                println!("      counterexample (replayed={}): {}", u.trace_replayed, steps.join(" -> "));
            }
        }
    }
    if !report.cosmetic_boundaries.is_empty() {
        println!(
            "\nCosmetic-only phase boundaries ({}): {}",
            report.cosmetic_boundaries.len(),
            report.cosmetic_boundaries.join(", ")
        );
    }
    println!(
        "\nOverall phase audit: {}",
        if report.overall_pass { "PASS" } else { "FAIL" }
    );
}

fn print_clock_audit_report(path: &str, report: &ClockAuditReport) {
    println!("=== JaquayScript Cyclic Clock & Anti-Starvation Audit: {path} ===");
    println!(
        "Backend: {} | States explored: {} | Truncated: {}",
        report.backend, report.states_explored, report.truncated
    );
    for clk in &report.clocks {
        let fat_str = match (clk.fatigue_limit, clk.max_reachable_fatigue, clk.exhaustion_reachable)
        {
            (Some(lim), Some(mf), Some(exh)) => {
                format!(" | fatigue max={mf}/{lim} (exhaustion_reachable={exh})")
            }
            _ => String::new(),
        };
        println!(
            "\nClock '{}' (days {}..{}, {} slots/day, playable={}):",
            clk.name, clk.min_day, clk.max_day, clk.slots_per_day, clk.total_playable_slots
        );
        println!(
            "  Reachable day/slots: {}/{} | deadline_reachable={}{fat_str}",
            clk.reachable_day_slots, clk.total_day_slots, clk.deadline_reachable
        );
        if !clk.day_rollovers_reached.is_empty() {
            let rolls: Vec<String> = clk
                .day_rollovers_reached
                .iter()
                .map(|(a, b)| format!("{a}->{b}"))
                .collect();
            println!("  Day rollovers reached: {}", rolls.join(", "));
        }
    }
    if !report.rest_safe_properties.is_empty() {
        println!("\nRest/exhaustion anti-starvation (`rest_safe`):");
        for p in &report.rest_safe_properties {
            println!("  [{:?}] {}: {}", p.verdict, p.name, p.detail);
        }
    }
    if !report.deadline_properties.is_empty() {
        println!("\nHard-deadline feasibility (`deadline_feasible`):");
        for p in &report.deadline_properties {
            println!("  [{:?}] {}: {}", p.verdict, p.name, p.detail);
        }
    }
    if !report.deadline_slacks.is_empty() {
        println!("\nDeadline slack analysis:");
        for s in &report.deadline_slacks {
            println!("  [{:?}] {} ({}): {}", s.verdict, s.name, s.clock_name, s.detail);
        }
    }
    if !report.schedule_collisions.is_empty() {
        println!("\nImpossible schedule collisions:");
        for c in &report.schedule_collisions {
            println!("  [{:?}] {} '{}': {}", c.verdict, c.kind, c.name, c.detail);
        }
    }
    println!(
        "\nOverall clock audit: {}",
        if report.overall_pass { "PASS" } else { "FAIL" }
    );
}
