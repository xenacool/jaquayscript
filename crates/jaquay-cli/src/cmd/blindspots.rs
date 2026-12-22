use crate::cmd::{format_trace_inline, write_cert_bundle};
use jaquay_checker::{
    BlindspotConfig, BlindspotReport, ConsequenceKind, PolicyKind, Verdict, audit_blindspots,
    emit_blindspots_certificates,
};
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::{Program, parse_program};
use std::process::ExitCode;

pub fn run_blindspots(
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
    let mut top_k = 5usize;
    let mut emit_cert_path: Option<String> = None;
    let mut json_out = false;
    let mut strict_consequences = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--strict-consequences" => strict_consequences = true,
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

    let when_ir = match &when_raw {
        Some(expr_src) => {
            let synth_src = format!("invariant __blindspots_when: {expr_src};");
            let synth_ast = match parse_program(&synth_src) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: invalid `--when` expression '{expr_src}': {e}");
                    return ExitCode::from(2);
                }
            };
            let mut ast_ext = ast.clone();
            ast_ext.properties.extend(synth_ast.properties);
            let c = match compile_program(&ast_ext) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("error: invalid `--when` expression '{expr_src}': {e}");
                    return ExitCode::from(2);
                }
            };
            match c.properties.last() {
                Some(jaquay_ir::IrProperty::Invariant { expr, .. }) => Some(expr.clone()),
                _ => return ExitCode::from(2),
            }
        }
        None => None,
    };

    let var_filter: Option<Vec<String>> = vars_raw.as_ref().map(|vs| {
        vs.split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect()
    });
    let scope_arg = when_raw.as_deref().zip(when_ir.as_ref());
    let bcfg = BlindspotConfig {
        max_states,
        epsilon,
        policy,
        top_k,
        ..BlindspotConfig::default()
    };
    match audit_blindspots(compiled, bcfg, scope_arg, var_filter.as_deref()) {
        Ok(report) => {
            if json_out {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report)
                        .expect("blindspot report serializes")
                );
            } else {
                print_blindspot_report(path, &report, max_states);
            }
            if let Some(ref cert_path) = emit_cert_path {
                match emit_blindspots_certificates(compiled, bcfg) {
                    Ok(bundle) => {
                        if let Err(e) = write_cert_bundle(cert_path, &bundle) {
                            eprintln!("error writing blindspots certificate bundle '{cert_path}': {e}");
                            return ExitCode::from(1);
                        }
                        if !json_out {
                            println!(
                                "[CERT] Wrote {} exact rational forward-absorption certificate(s) to '{cert_path}' (verify with `jaquay verify-cert {cert_path}`).",
                                bundle.certificates.len()
                            );
                        }
                    }
                    Err(e) => {
                        eprintln!("error emitting blindspots certificates: {e}");
                        return ExitCode::from(1);
                    }
                }
            }
            let consequence_fail = strict_consequences
                && (report
                    .consequence_depth
                    .iter()
                    .any(|c| c.verdict != Verdict::Pass)
                    || report.emit_collapse.iter().any(|e| e.flagged));
            if report.truncated || consequence_fail {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(e) => {
            eprintln!("blindspots error: {e}");
            ExitCode::from(1)
        }
    }
}

pub(crate) fn print_blindspot_report(path: &str, r: &BlindspotReport, max_states: usize) {
    println!("=== JaquayScript Reaction Blindspot & Wildcard-Pressure Audit: {path} ===");
    println!(
        "States: {} | Policy: {} | Truncated: {} | eps: {:e}",
        r.states_explored,
        r.policy.as_str(),
        r.truncated,
        r.epsilon
    );
    if r.truncated {
        println!(
            "  [BOUNDED_UNKNOWN] Exploration hit max_states={max_states}; blindspot claims withheld (use --max-states to increase)."
        );
        return;
    }

    let regions_with_unused: Vec<_> = r
        .region_blindspots
        .iter()
        .filter(|rb| !rb.unused_active_vars.is_empty())
        .collect();
    println!();
    if regions_with_unused.is_empty() {
        println!("Region unused active variables: none (all active region variables are observed).");
    } else {
        println!("Region unused active variables ({} region(s)):", regions_with_unused.len());
        for rb in regions_with_unused {
            let vars: Vec<String> = rb
                .unused_active_vars
                .iter()
                .map(|u| format!("{} ({} vals: {})", u.var_name, u.distinct_values, u.sample_values.join("|")))
                .collect();
            println!(
                "  {:<20} ({:>4} states, {}/{} active vars observed) -> UNUSED: {}",
                rb.region,
                rb.reachable_states,
                rb.observed_active_var_count,
                rb.active_var_count,
                vars.join(", ")
            );
        }
    }

    let nodes_with_blindspots: Vec<_> = r
        .node_blindspots
        .iter()
        .filter(|nb| !nb.unused_active_vars.is_empty() || nb.unobserved_entropy_bits > 1e-6)
        .collect();
    println!();
    if nodes_with_blindspots.is_empty() {
        println!("Dialogue node blindspots: none (all active world variables observed at every reachable node).");
    } else {
        println!("Dialogue node unobserved entropy & unused variables:");
        for nb in nodes_with_blindspots {
            let kind = if nb.ambient { "ambient" } else { "node" };
            let loc = nb.location.as_deref().unwrap_or("<unlocated>");
            let unused: Vec<String> = nb
                .unused_active_vars
                .iter()
                .map(|u| format!("{}({})", u.var_name, u.distinct_values))
                .collect();
            println!(
                "  [{kind:<7}] {:<22} @ {:<16} hit={:6.2}% | H(W)={:.3} H(obs)={:.3} H_unobs={:.3} bits | unused: {}",
                nb.node,
                loc,
                nb.entry_hit_mass.mid() * 100.0,
                nb.world_entropy_bits,
                nb.observed_entropy_bits,
                nb.unobserved_entropy_bits,
                if unused.is_empty() {
                    "-".to_string()
                } else {
                    unused.join(", ")
                }
            );
        }
    }

    if !r.wildcard_tables.is_empty() {
        println!();
        println!("Reaction `match` wildcard pressure & wasted narrative entropy:");
        for wt in &r.wildcard_tables {
            let tag = if wt.wildcard_absorbed_count > 0 {
                format!(
                    "wildcard={}/{} tuples ({:5.1}% of hit mass)",
                    wt.wildcard_absorbed_count,
                    wt.total_reachable_tuples,
                    wt.wildcard_pressure_ratio * 100.0
                )
            } else {
                format!("specialized={}/{} tuples (0% wildcard)", wt.specialized_tuple_count, wt.total_reachable_tuples)
            };
            println!(
                "  {} | hit={:6.2}% | {tag} | H(S)={:.3} H(A)={:.3} wasted={:.3} bits",
                wt.table_name,
                wt.total_hit_mass.mid() * 100.0,
                wt.state_entropy_bits,
                wt.arm_entropy_bits,
                wt.wasted_entropy_bits
            );
            for (idx, ab) in wt.top_absorbed.iter().enumerate() {
                let tup_lbl = if ab.tuple.len() == 1 {
                    ab.tuple[0].clone()
                } else {
                    format!("({})", ab.tuple.join(", "))
                };
                println!(
                    "      #{}: {} absorbed by `{}` | policy={:6.2}% (share {:5.1}%) | trace [replayed:{}]: {}",
                    idx + 1,
                    tup_lbl,
                    ab.absorbed_by,
                    ab.policy_mass.mid() * 100.0,
                    ab.conditional_share * 100.0,
                    ab.trace_replayed,
                    format_trace_inline(&ab.witness_trace)
                );
                let skel_one_line = ab.skeleton.replace('\n', "  ");
                println!("          skeleton: {skel_one_line}");
            }
        }
    }

    println!();
    if let Some(note) = &r.surprising_scope_note {
        println!("Surprising / low-PMI combinations: {note}");
    } else if r.surprising_combinations.is_empty() {
        let scope_str = r.scope_label.as_deref().unwrap_or("<terminal states>");
        println!("Surprising / low-PMI combinations at {scope_str}: none.");
    } else {
        let scope_str = r.scope_label.as_deref().unwrap_or("<terminal states>");
        println!("Surprising / low-PMI combinations at {scope_str}:");
        for sc in &r.surprising_combinations {
            let pmi_str = match sc.pmi_bits {
                Some(v) => format!("{v:+.3} bits"),
                None => "-inf bits".to_string(),
            };
            println!(
                "  ({} == {}, {} == {}) | P_policy={:6.2}% | PMI={} | MDP_max={:6.2}% | [{}]",
                sc.var_a,
                sc.val_a,
                sc.var_b,
                sc.val_b,
                sc.joint_policy_prob * 100.0,
                pmi_str,
                sc.mdp_max_prob.mid() * 100.0,
                sc.reason
            );
            println!(
                "      witness [replayed:{}]: {}",
                sc.trace_replayed,
                format_trace_inline(&sc.witness_trace)
            );
        }
    }
    if !r.interjection_blindspots.is_empty() {
        println!();
        println!("Companion interjection hooks (reachability & policy hit mass):");
        for ij in &r.interjection_blindspots {
            let badge = if ij.dead {
                " [DEAD]"
            } else if ij.hit_mass.hi < 0.05 {
                " [LOW_REACH]"
            } else {
                ""
            };
            let slot_lbl = match &ij.slot {
                Some(s) => format!(" [slot:{s}]"),
                None => String::new(),
            };
            let amb_lbl = if ij.ambient { " [ambient]" } else { "" };
            println!(
                "  {} :: {}{slot_lbl}{amb_lbl} | firing_states={} | P_policy={:6.2}%{badge} | guard: {}",
                ij.node,
                ij.actor,
                ij.firing_states,
                ij.hit_mass.mid() * 100.0,
                ij.guard
            );
        }
    }
    if !r.phase_audits.is_empty() {
        println!();
        println!("World-phase mutation audit:");
        for pa in &r.phase_audits {
            let mono = if !pa.monotonic_declared {
                "non-monotonic"
            } else if pa.monotonic_pass {
                "monotonic OK"
            } else {
                "MONOTONICITY VIOLATED"
            };
            println!("  phase `{}` ({mono}):", pa.var_name);
            for bd in &pa.boundaries {
                let cos = if bd.cosmetic_only { " [COSMETIC-ONLY]" } else { "" };
                println!(
                    "    {} -> {}: +{} / -{} nav edges, +{} / -{} regions, +{} / -{} nodes, {} actor(s) changed{cos}",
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
    if !r.consequence_depth.is_empty() {
        println!();
        println!("Consequence-depth audit (convergence & choice variables):");
        for cd in &r.consequence_depth {
            let kind_lbl = match cd.kind {
                ConsequenceKind::Mechanical => "MECHANICAL",
                ConsequenceKind::TerminalProseOnly => "TERMINAL-PROSE",
                ConsequenceKind::WriteOnly => "WRITE-ONLY",
            };
            let badge = match cd.verdict {
                Verdict::Pass => "[PASS]",
                Verdict::Fail => "[WARN]",
                Verdict::BoundedUnknown => "[UNKNOWN]",
                _ => "[INFO]",
            };
            println!(
                "  {badge} `{}` [{kind_lbl}] ({} val(s) | nav={}, act={}, dlg={}, emit={}, prose={}): {}",
                cd.var_name,
                cd.reachable_distinct_values,
                cd.navmap_edges_reading,
                cd.action_guards_reading,
                cd.dialogue_gates_reading,
                cd.distinct_emit_signatures,
                cd.prose_only_reads,
                cd.detail,
            );
        }
    }
    if !r.emit_collapse.is_empty() {
        println!();
        println!("Host-effect (<<emit>>) collapse audit per <<match>> table:");
        for ec in &r.emit_collapse {
            let badge = if ec.flagged {
                if ec.verdict == Verdict::BoundedUnknown {
                    "[UNKNOWN]"
                } else {
                    "[COLLAPSE]"
                }
            } else {
                "[PASS]"
            };
            println!(
                "  {badge} {} | arms={}/{} -> distinct_emits={} (collapse={:5.1}%, mech_downstream={}): {}",
                ec.table_name,
                ec.reachable_arm_count,
                ec.declared_arm_count,
                ec.distinct_emit_signatures,
                ec.emit_collapse_ratio * 100.0,
                ec.has_mechanical_downstream,
                ec.detail,
            );
        }
    }
}
