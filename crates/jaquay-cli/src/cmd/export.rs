use crate::cmd::compile_cli_bool_expr;
use crate::export_smv;
use jaquay_checker::{
    CubeExportConfig, PolicyKind, QuotientExportConfig, SymbolicConfig, export_cubes_explicit,
    export_cubes_symbolic, export_quotient_explicit, export_quotient_symbolic, format_cubes_text,
    format_quotient_ndjson,
};
use jaquay_ir::CompiledProgram;
use jaquay_lang::Program;
use std::fs;
use std::process::ExitCode;

pub fn run_export(
    ast: &Program,
    compiled: &CompiledProgram,
    path: &str,
    args: &[String],
) -> ExitCode {
    let mut format: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut vars_raw: Option<String> = None;
    let mut at_node: Option<String> = None;
    let mut when_raw: Option<String> = None;
    let mut use_symbolic = false;
    let mut json_out = false;
    let mut include_topology = false;
    let mut policy = PolicyKind::Uniform;
    let mut max_states: usize = 100_000;
    let mut max_bdd_nodes: usize = SymbolicConfig::default().max_bdd_nodes;
    let mut max_cubes: usize = CubeExportConfig::default().max_cubes;
    let mut max_classes: usize = QuotientExportConfig::default().max_classes;
    let mut epsilon: f64 = 1e-9;
    let mut smc_on_bounded = false;
    let mut smc_samples: usize = QuotientExportConfig::default().smc_samples;
    let mut smc_max_steps: usize = QuotientExportConfig::default().smc_max_steps;
    let mut smc_alpha: f64 = QuotientExportConfig::default().smc_alpha;
    let mut smc_seed: u64 = QuotientExportConfig::default().smc_seed;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                i += 1;
                format = args.get(i).cloned();
            }
            "--out" => {
                i += 1;
                let Some(p) = args.get(i) else {
                    eprintln!("error: --out expects a destination file path");
                    return ExitCode::from(2);
                };
                out_path = Some(p.clone());
            }
            "--vars" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: --vars expects a comma-separated list of variables");
                    return ExitCode::from(2);
                };
                vars_raw = Some(v.clone());
            }
            "--at-node" => {
                i += 1;
                let Some(n) = args.get(i) else {
                    eprintln!("error: --at-node expects a dialogue node title");
                    return ExitCode::from(2);
                };
                at_node = Some(n.clone());
            }
            "--when" => {
                i += 1;
                let Some(w) = args.get(i) else {
                    eprintln!("error: --when expects a boolean expression");
                    return ExitCode::from(2);
                };
                when_raw = Some(w.clone());
            }
            "--symbolic" => use_symbolic = true,
            "--json" => json_out = true,
            "--lint-topology" => include_topology = true,
            "--smc-on-bounded" => smc_on_bounded = true,
            "--policy" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()) {
                    Some("uniform") => policy = PolicyKind::Uniform,
                    Some("no-backtrack") | Some("uniform_no_backtrack") => {
                        policy = PolicyKind::UniformNoBacktrack;
                    }
                    other => {
                        eprintln!(
                            "error: unknown --policy '{}' (expected 'uniform' or 'no-backtrack')",
                            other.unwrap_or("<missing>")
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
            "--max-bdd-nodes" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => max_bdd_nodes = n,
                    _ => {
                        eprintln!("error: --max-bdd-nodes expects a positive integer");
                        return ExitCode::from(2);
                    }
                }
            }
            "--max-cubes" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => max_cubes = n,
                    _ => {
                        eprintln!("error: --max-cubes expects a positive integer");
                        return ExitCode::from(2);
                    }
                }
            }
            "--max-classes" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    Some(n) if n > 0 => max_classes = n,
                    _ => {
                        eprintln!("error: --max-classes expects a positive integer");
                        return ExitCode::from(2);
                    }
                }
            }
            "--eps" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    Some(v) if v.is_finite() && v > 0.0 => epsilon = v,
                    _ => {
                        eprintln!("error: --eps expects a positive finite number");
                        return ExitCode::from(2);
                    }
                }
            }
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
                    Some(v) if v.is_finite() && v > 0.0 && v < 1.0 => smc_alpha = v,
                    _ => {
                        eprintln!("error: --alpha expects a number in (0, 1)");
                        return ExitCode::from(2);
                    }
                }
            }
            "--seed" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<u64>().ok()) {
                    Some(v) => smc_seed = v,
                    None => {
                        eprintln!("error: --seed expects an unsigned 64-bit integer");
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

    let var_names_opt: Option<Vec<String>> = vars_raw.map(|vs| {
        vs.split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect()
    });
    let when_ir = match &when_raw {
        Some(wsrc) => match compile_cli_bool_expr(ast, "--when", wsrc) {
            Ok(e) => Some(e),
            Err(msg) => {
                eprintln!("error: {msg}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let write_or_print = |content: &str, label: &str| -> ExitCode {
        if let Some(dst) = &out_path {
            if let Err(e) = fs::write(dst, content) {
                eprintln!("error: failed to write '{dst}': {e}");
                return ExitCode::from(2);
            }
            println!("Exported {label} to {dst}");
        } else {
            print!("{content}");
        }
        ExitCode::SUCCESS
    };

    match format.as_deref() {
        Some("smv") => match export_smv::export_smv(compiled, path) {
            Ok(smv) => write_or_print(&smv, "NuXmv SMV model"),
            Err(e) => {
                eprintln!("error: {e}");
                ExitCode::from(1)
            }
        },
        Some("cubes") => {
            let res = if use_symbolic {
                export_cubes_symbolic(
                    compiled,
                    var_names_opt.as_deref(),
                    at_node.as_deref(),
                    when_ir.as_ref(),
                    when_raw,
                    SymbolicConfig {
                        max_bdd_nodes,
                        ..SymbolicConfig::default()
                    },
                    max_cubes,
                    true,
                )
            } else {
                export_cubes_explicit(
                    compiled,
                    var_names_opt.as_deref(),
                    at_node.as_deref(),
                    when_ir.as_ref(),
                    when_raw,
                    CubeExportConfig {
                        max_states,
                        max_cubes,
                        policy,
                        epsilon,
                        ..CubeExportConfig::default()
                    },
                )
            };
            match res {
                Ok(rep) => {
                    let body = if json_out {
                        format!(
                            "{}\n",
                            serde_json::to_string_pretty(&rep)
                                .expect("cube export report serializes")
                        )
                    } else {
                        format_cubes_text(&rep)
                    };
                    write_or_print(&body, "disjoint prime-implicant cubes")
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    if e.contains("unknown state variable")
                        || e.contains("unknown dialogue node")
                    {
                        ExitCode::from(2)
                    } else {
                        ExitCode::from(1)
                    }
                }
            }
        }
        Some("ndjson") => {
            let res = if use_symbolic {
                export_quotient_symbolic(
                    compiled,
                    var_names_opt.as_deref(),
                    SymbolicConfig {
                        max_bdd_nodes,
                        ..SymbolicConfig::default()
                    },
                    max_classes,
                    max_cubes.min(256),
                )
            } else {
                export_quotient_explicit(
                    compiled,
                    var_names_opt.as_deref(),
                    QuotientExportConfig {
                        max_states,
                        max_classes,
                        max_cubes_per_class: max_cubes.min(256),
                        policy,
                        epsilon,
                        smc_on_bounded,
                        smc_samples,
                        smc_max_steps,
                        smc_alpha,
                        smc_seed,
                        include_topology,
                        ..QuotientExportConfig::default()
                    },
                )
            };
            match res {
                Ok(rep) => {
                    if json_out {
                        let body = format!(
                            "{}\n",
                            serde_json::to_string_pretty(&rep)
                                .expect("quotient export report serializes")
                        );
                        write_or_print(&body, "reaction-quotient JSON")
                    } else {
                        match format_quotient_ndjson(&rep) {
                            Ok(ndjson) => write_or_print(&ndjson, "reaction-quotient NDJSON"),
                            Err(e) => {
                                eprintln!("error: {e}");
                                ExitCode::from(1)
                            }
                        }
                    }
                }
                Err(e) => {
                    eprintln!("error: {e}");
                    if e.contains("unknown state variable")
                        || e.contains("unknown dialogue node")
                    {
                        ExitCode::from(2)
                    } else {
                        ExitCode::from(1)
                    }
                }
            }
        }
        other => {
            eprintln!(
                "error: --format expects 'smv', 'cubes', or 'ndjson' (got {})",
                other.unwrap_or("<missing>")
            );
            ExitCode::from(2)
        }
    }
}
