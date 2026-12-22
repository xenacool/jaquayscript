use crate::cmd::blindspots::print_blindspot_report;
use crate::cmd::write_cert_bundle;
use jaquay_checker::{
    BlindspotConfig, PolicyKind, SmcConfig, SmcReport, SmcVerdict, StatsConfig,
    analyze_program_stats, audit_blindspots, emit_stats_certificates, smc_program,
};
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::{Program, parse_program};
use std::process::ExitCode;

pub fn run_stats(
    ast: &Program,
    compiled: &CompiledProgram,
    path: &str,
    args: &[String],
) -> ExitCode {
    let mut max_states = 100_000usize;
    let mut epsilon = 1e-9f64;
    let mut policy = PolicyKind::Uniform;
    let mut vars_raw: Option<String> = None;
    let mut when_raw: Option<String> = None;
    let mut target_raw: Option<String> = None;
    let mut use_smc = false;
    let mut smc_on_bounded = false;
    let mut smc_samples = 2_000usize;
    let mut smc_max_steps = 256usize;
    let mut smc_alpha = 0.01f64;
    let mut smc_seed = 42u64;
    let mut smc_half_width: Option<f64> = None;
    let mut with_coverage = false;
    let mut top_k = 5usize;
    let mut emit_cert_path: Option<String> = None;
    let mut json_out = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--coverage" => with_coverage = true,
            "--top-k" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(k) if k > 0 => top_k = k,
                    _ => {
                        eprintln!("error: --top-k expects a positive integer");
                        return ExitCode::from(2);
                    }
                }
            }
            "--smc" => use_smc = true,
            "--smc-on-bounded" => smc_on_bounded = true,
            "--samples" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => smc_samples = n,
                    _ => {
                        eprintln!("error: --samples expects a positive integer");
                        return ExitCode::from(2);
                    }
                }
            }
            "--max-steps" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => smc_max_steps = n,
                    _ => {
                        eprintln!("error: --max-steps expects a positive integer");
                        return ExitCode::from(2);
                    }
                }
            }
            "--alpha" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    Some(a) if a.is_finite() && a > 0.0 && a < 1.0 => smc_alpha = a,
                    _ => {
                        eprintln!("error: --alpha expects a float in (0, 1)");
                        return ExitCode::from(2);
                    }
                }
            }
            "--seed" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<u64>().ok()) {
                    Some(s) => smc_seed = s,
                    None => {
                        eprintln!("error: --seed expects an unsigned 64-bit integer");
                        return ExitCode::from(2);
                    }
                }
            }
            "--half-width" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    Some(w) if w.is_finite() && w > 0.0 && w < 0.5 => {
                        smc_half_width = Some(w);
                    }
                    _ => {
                        eprintln!("error: --half-width expects a float in (0, 0.5)");
                        return ExitCode::from(2);
                    }
                }
            }
            "--vars" => {
                i += 1;
                vars_raw = args.get(i).cloned();
                if vars_raw.is_none() {
                    eprintln!("error: --vars expects a comma-separated list of variables");
                    return ExitCode::from(2);
                }
            }
            "--when" => {
                i += 1;
                when_raw = args.get(i).cloned();
                if when_raw.is_none() {
                    eprintln!("error: --when expects a boolean expression");
                    return ExitCode::from(2);
                }
            }
            "--target" => {
                i += 1;
                target_raw = args.get(i).cloned();
                if target_raw.is_none() {
                    eprintln!("error: --target expects a boolean expression");
                    return ExitCode::from(2);
                }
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

    let compile_bool_expr =
        |label: &str, expr_src: &str| -> Result<jaquay_ir::IrExpr, ExitCode> {
            let synth_src = format!("invariant __stats_expr: {expr_src};");
            let synth_ast = parse_program(&synth_src).map_err(|e| {
                eprintln!("error: invalid `{label}` expression '{expr_src}': {e}");
                ExitCode::from(2)
            })?;
            let mut ast_ext = ast.clone();
            ast_ext.properties.extend(synth_ast.properties);
            let c = compile_program(&ast_ext).map_err(|e| {
                eprintln!("error: invalid `{label}` expression '{expr_src}': {e}");
                ExitCode::from(2)
            })?;
            match c.properties.last() {
                Some(jaquay_ir::IrProperty::Invariant { expr, .. }) => Ok(expr.clone()),
                _ => Err(ExitCode::from(2)),
            }
        };

    let target_ir = match &target_raw {
        Some(s) => match compile_bool_expr("--target", s) {
            Ok(e) => Some(e),
            Err(code) => return code,
        },
        None => None,
    };
    let when_ir = match &when_raw {
        Some(s) => match compile_bool_expr("--when", s) {
            Ok(e) => Some(e),
            Err(code) => return code,
        },
        None => None,
    };
    let mut vars_ir = Vec::new();
    if let Some(vs) = &vars_raw {
        for raw_name in vs.split(',').map(|s| s.trim()).filter(|s| !s.is_empty()) {
            let Some(v) = compiled.vars.iter().find(|v| v.name == raw_name) else {
                eprintln!("error: unknown state variable '{raw_name}' in --vars");
                return ExitCode::from(2);
            };
            vars_ir.push((
                v.name.clone(),
                jaquay_ir::IrExpr::Var(v.id),
                v.ty.clone(),
            ));
        }
    }

    let target_arg = target_raw.as_deref().zip(target_ir.as_ref());
    let scope_arg = when_raw.as_deref().zip(when_ir.as_ref());
    let smc_cfg = SmcConfig {
        max_samples: smc_samples,
        max_steps: smc_max_steps,
        alpha: smc_alpha,
        seed: smc_seed,
        policy,
        target_half_width: smc_half_width,
        stop_when_properties_decided: false,
    };

    if use_smc {
        return run_smc_cli(compiled, path, smc_cfg, target_arg, scope_arg, &vars_ir, json_out, false);
    }

    let cfg = StatsConfig {
        max_states,
        epsilon,
        policy,
        ..StatsConfig::default()
    };
    match analyze_program_stats(compiled, cfg, target_arg, scope_arg, &vars_ir) {
        Ok(report) => {
            if report.truncated && smc_on_bounded {
                return run_smc_cli(
                    compiled,
                    path,
                    smc_cfg,
                    target_arg,
                    scope_arg,
                    &vars_ir,
                    json_out,
                    true,
                );
            }
            let coverage_report = if with_coverage && !report.truncated {
                let var_names_filter: Option<Vec<String>> = if vars_ir.is_empty() {
                    None
                } else {
                    Some(vars_ir.iter().map(|(n, _, _)| n.clone()).collect())
                };
                let bcfg = BlindspotConfig {
                    max_states,
                    epsilon,
                    policy,
                    top_k,
                    ..BlindspotConfig::default()
                };
                match audit_blindspots(
                    compiled,
                    bcfg,
                    scope_arg,
                    var_names_filter.as_deref(),
                ) {
                    Ok(br) => Some(br),
                    Err(e) => {
                        eprintln!("blindspots error: {e}");
                        return ExitCode::from(1);
                    }
                }
            } else {
                None
            };
            if json_out {
                if let Some(cov) = &coverage_report {
                    let combined = serde_json::json!({
                        "stats": report,
                        "coverage": cov,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&combined)
                            .expect("combined stats/coverage report serializes")
                    );
                } else {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&report)
                            .expect("stats report serializes")
                    );
                }
            } else {
                println!(
                    "=== JaquayScript Exact Probabilistic & Branch-Mass Audit: {path} ==="
                );
                println!(
                    "States: {} | MDP player choices: {} | Policy: {} | Truncated: {} | eps: {:e}",
                    report.states_explored,
                    report.mdp_player_choices,
                    report.policy.as_str(),
                    report.truncated,
                    report.epsilon
                );
                if report.truncated {
                    println!(
                        "  [BOUNDED_UNKNOWN] Exploration hit max_states={max_states}; failing closed (use --max-states to increase)."
                    );
                    return ExitCode::from(1);
                }
                if let Some(t) = &report.target_summary {
                    println!();
                    println!("Target `{}`:", t.expr_label);
                    println!(
                        "  Policy ({}) P = {:.6} ([{:.6}, {:.6}]) | MDP P_min = [{:.6}, {:.6}] | MDP P_max = [{:.6}, {:.6}]",
                        report.policy.as_str(),
                        t.policy_prob.mid(),
                        t.policy_prob.lo,
                        t.policy_prob.hi,
                        t.mdp_min.lo,
                        t.mdp_min.hi,
                        t.mdp_max.lo,
                        t.mdp_max.hi
                    );
                }
                if !report.outcome_masses.is_empty() {
                    println!();
                    let scope_str =
                        report.scope_label.as_deref().unwrap_or("<terminal states>");
                    println!(
                        "Outcome mass over ({}) at {} (total policy mass = {:.6}):",
                        report.var_names.join(", "),
                        scope_str,
                        report.total_policy_outcome_mass.mid()
                    );
                    for om in &report.outcome_masses {
                        let label = if om.tuple.len() == 1 {
                            om.tuple[0].clone()
                        } else {
                            format!("({})", om.tuple.join(", "))
                        };
                        let pct = om.policy_prob.mid() * 100.0;
                        let rare = if om.policy_prob.hi < 0.01 {
                            " [RARE <1%]"
                        } else {
                            ""
                        };
                        println!(
                            "  {:<32} policy={:6.2}% ({:.6}) | MDP=[{:.4}, {:.4}]{rare}",
                            label,
                            pct,
                            om.policy_prob.mid(),
                            om.mdp_min.mid(),
                            om.mdp_max.mid()
                        );
                    }
                }
                if !report.match_arm_masses.is_empty() {
                    println!();
                    println!("Reaction `match` arm hitting probabilities:");
                    for arm in &report.match_arm_masses {
                        let pct = arm.policy_hit_prob.mid() * 100.0;
                        let tag = if arm.mdp_max_hit_prob.hi <= 1e-12 {
                            " [DEAD]"
                        } else if arm.policy_hit_prob.hi < 0.01 {
                            " [RARE <1%]"
                        } else {
                            ""
                        };
                        println!(
                            "  {} :: {:<28} policy={:6.2}% | MDP_max={:6.2}%{tag}",
                            arm.table_name,
                            arm.pattern_label,
                            pct,
                            arm.mdp_max_hit_prob.mid() * 100.0
                        );
                    }
                }
                if !report.interjection_masses.is_empty() {
                    println!();
                    println!("Companion interjection hitting probabilities:");
                    for ij in &report.interjection_masses {
                        let loc_lbl = match &ij.slot {
                            Some(s) => format!("{}::{} (slot {})", ij.node, ij.actor, s),
                            None => format!("{}::{}", ij.node, ij.actor),
                        };
                        let badge = if ij.dead {
                            " [DEAD]"
                        } else if ij.policy_hit_prob.hi < 0.01 {
                            " [RARE <1%]"
                        } else {
                            ""
                        };
                        let once_lbl = if ij.once { " [once]" } else { "" };
                        println!(
                            "  {:<32} policy={:6.2}% | MDP=[{:.4}, {:.4}]{once_lbl}{badge}",
                            loc_lbl,
                            ij.policy_hit_prob.mid() * 100.0,
                            ij.mdp_min_hit_prob.mid(),
                            ij.mdp_max_hit_prob.mid()
                        );
                    }
                }
                if !report.choice_impacts.is_empty() {
                    println!();
                    println!("Choice impact (Total Variation & Mutual Information):");
                    for ci in &report.choice_impacts {
                        println!(
                            "  {}: TV = {:.4} | MI = {:.4} bits | mass(A) = {:.4}, mass(B) = {:.4}",
                            ci.name,
                            ci.tv_distance,
                            ci.mutual_info_bits,
                            ci.branch_a_mass.mid(),
                            ci.branch_b_mass.mid()
                        );
                    }
                }
                if let Some(cov) = &coverage_report {
                    println!();
                    print_blindspot_report(path, cov, max_states);
                }
            }
            if let Some(ref cert_path) = emit_cert_path {
                match emit_stats_certificates(compiled, cfg, target_arg) {
                    Ok(bundle) => {
                        if let Err(e) = write_cert_bundle(cert_path, &bundle) {
                            eprintln!("error writing stats certificate bundle '{cert_path}': {e}");
                            return ExitCode::from(1);
                        }
                        if !json_out {
                            println!(
                                "[CERT] Wrote {} exact rational SIVI certificate(s) to '{cert_path}' (verify with `jaquay verify-cert {cert_path}`).",
                                bundle.certificates.len()
                            );
                        }
                    }
                    Err(e) => {
                        eprintln!("error emitting stats certificates: {e}");
                        return ExitCode::from(1);
                    }
                }
            }
            if report.truncated {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(e) => {
            eprintln!("stats error: {e}");
            ExitCode::from(1)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_smc_cli(
    compiled: &jaquay_ir::CompiledProgram,
    path: &str,
    cfg: SmcConfig,
    target: Option<(&str, &jaquay_ir::IrExpr)>,
    scope: Option<(&str, &jaquay_ir::IrExpr)>,
    vars: &[(String, jaquay_ir::IrExpr, jaquay_ir::IrType)],
    json_out: bool,
    fallback_from_bounded: bool,
) -> ExitCode {
    match smc_program(compiled, cfg, target, scope, vars) {
        Ok(report) => {
            if json_out {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report).expect("SMC report serializes")
                );
            } else {
                print_smc_report(path, &report, fallback_from_bounded);
            }
            if report.verdict == SmcVerdict::SequentialFail {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(e) => {
            eprintln!("smc error: {e}");
            ExitCode::from(1)
        }
    }
}

fn print_smc_report<A>(path: &str, r: &SmcReport<A>, fallback_from_bounded: bool) {
    println!("=== JaquayScript Anytime-Valid Sequential SMC (Betting E-Process): {path} ===");
    if fallback_from_bounded {
        println!("  [FALLBACK] Exact exploration exceeded max_states; switched to anytime-valid SMC.");
    }
    println!(
        "Verdict: {} (distribution-free anytime-valid CS, NOT an exhaustive proof)",
        r.verdict.as_str()
    );
    println!(
        "Samples: {} / {} | Max steps: {} | Policy: {} | alpha: {} | Seed: {} | Stopped early: {} | Horizon-truncated: {}",
        r.samples_run,
        r.max_samples,
        r.max_steps,
        r.policy.as_str(),
        r.alpha,
        r.seed,
        r.stopped_early,
        r.horizon_truncated_rollouts
    );
    if r.runtime_violation_rollouts > 0 {
        println!(
            "  [WARNING] {} rollout(s) encountered runtime contract violations.",
            r.runtime_violation_rollouts
        );
    }
    if let Some(t) = &r.target_estimate {
        println!();
        println!("Target `{}`:", t.label);
        println!(
            "  [{}] est = {:.6} ({}/{} hits) | anytime-valid (1-{}) CS = [{:.6}, {:.6}] | horizon-truncated = {}",
            t.verdict.as_str(),
            t.estimate,
            t.hits,
            t.samples,
            t.alpha,
            t.cs_lo,
            t.cs_hi,
            t.horizon_truncated_rollouts
        );
    }
    if !r.outcome_masses.is_empty() {
        println!();
        let scope_str = r.scope_label.as_deref().unwrap_or("<terminal states>");
        println!(
            "Outcome mass over ({}) at {} (per-arm anytime-valid alpha={}):",
            r.var_names.join(", "),
            scope_str,
            r.alpha
        );
        for om in &r.outcome_masses {
            let label = if om.tuple.len() == 1 {
                om.tuple[0].clone()
            } else {
                format!("({})", om.tuple.join(", "))
            };
            let rare = if om.rare_below_1pct { " [RARE <1%]" } else { "" };
            println!(
                "  {:<32} est={:6.2}% ({:>5}/{}) | CS=[{:.4}, {:.4}]{rare}",
                label,
                om.estimate * 100.0,
                om.hits,
                r.samples_run,
                om.cs_lo,
                om.cs_hi
            );
        }
    }
    if !r.match_arm_masses.is_empty() {
        println!();
        println!("Reaction `match` arm hitting probabilities (anytime-valid CS):");
        for arm in &r.match_arm_masses {
            let rare = if arm.rare_below_1pct { " [RARE <1%]" } else { "" };
            println!(
                "  {} :: {:<28} est={:6.2}% ({:>5}/{}) | CS=[{:.4}, {:.4}]{rare}",
                arm.table_name,
                arm.pattern_label,
                arm.estimate * 100.0,
                arm.hits,
                r.samples_run,
                arm.cs_lo,
                arm.cs_hi
            );
        }
    }
    if !r.property_results.is_empty() {
        println!();
        println!("Declarative probabilistic properties (policy DTMC sequential e-process):");
        for p in &r.property_results {
            println!(
                "  [{}] {:22} ({} {} {:.4}) | est={:.4} | CS=[{:.4}, {:.4}] | E_pass={:.2}, E_fail={:.2}",
                p.verdict.as_str(),
                p.name,
                p.kind,
                p.op,
                p.threshold,
                p.estimate,
                p.cs_lo,
                p.cs_hi,
                p.e_value_pass,
                p.e_value_fail
            );
        }
    }
}
