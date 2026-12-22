use jaquay_checker::{
    CheckConfig, SymbolicConfig, compute_reaction_matrix_explicit,
    compute_reaction_matrix_symbolic,
};
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::{Program, parse_program};
use std::process::ExitCode;

pub fn run_matrix(
    ast: &Program,
    compiled: &CompiledProgram,
    path: &str,
    args: &[String],
) -> ExitCode {
    let mut vars_raw: Option<String> = None;
    let mut at_node: Option<String> = None;
    let mut when_raw: Option<String> = None;
    let mut use_symbolic = false;
    let mut max_states = 100_000usize;
    let mut max_bdd_nodes = SymbolicConfig::default().max_bdd_nodes;
    let mut json_out = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--vars" => {
                i += 1;
                if let Some(v) = args.get(i) {
                    vars_raw = Some(v.clone());
                } else {
                    eprintln!("error: --vars expects a comma-separated list of variables");
                    return ExitCode::from(2);
                }
            }
            "--at-node" => {
                i += 1;
                if let Some(n) = args.get(i) {
                    at_node = Some(n.clone());
                } else {
                    eprintln!("error: --at-node expects a dialogue node title");
                    return ExitCode::from(2);
                }
            }
            "--when" => {
                i += 1;
                if let Some(w) = args.get(i) {
                    when_raw = Some(w.clone());
                } else {
                    eprintln!("error: --when expects a boolean expression");
                    return ExitCode::from(2);
                }
            }
            "--symbolic" => use_symbolic = true,
            "--json" => json_out = true,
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
            other => {
                eprintln!("error: unknown flag '{other}'");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }
    let Some(vars_str) = vars_raw else {
        eprintln!("error: `jaquay matrix` requires `--vars v1,v2,...`");
        return ExitCode::from(2);
    };
    let var_names: Vec<String> = vars_str
        .split(',')
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .collect();
    let when_ir = if let Some(ref wsrc) = when_raw {
        let synth_src = format!("invariant __matrix_when: {wsrc};");
        let synth_ast = match parse_program(&synth_src) {
            Ok(p) => p,
            Err(e) => {
                eprintln!("error: invalid `--when` expression '{wsrc}': {e}");
                return ExitCode::from(2);
            }
        };
        let mut ast_with_when = ast.clone();
        ast_with_when.properties.extend(synth_ast.properties);
        match compile_program(&ast_with_when) {
            Ok(c) => match c.properties.last() {
                Some(jaquay_ir::IrProperty::Invariant { expr, .. }) => Some(expr.clone()),
                _ => None,
            },
            Err(e) => {
                eprintln!("error: invalid `--when` expression '{wsrc}': {e}");
                return ExitCode::from(2);
            }
        }
    } else {
        None
    };
    let res = if use_symbolic {
        compute_reaction_matrix_symbolic(
            compiled,
            &var_names,
            at_node.as_deref(),
            when_ir.as_ref(),
            when_raw.clone(),
            SymbolicConfig {
                max_bdd_nodes,
                ..SymbolicConfig::default()
            },
        )
    } else {
        compute_reaction_matrix_explicit(
            compiled,
            &var_names,
            at_node.as_deref(),
            when_ir.as_ref(),
            when_raw.clone(),
            CheckConfig { max_states },
        )
    };
    match res {
        Ok(report) => {
            if json_out {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report)
                        .expect("matrix report serializes")
                );
            } else {
                println!("=== JaquayScript Reaction Matrix ({}): {path} ===", report.backend);
                println!("Variables: ({})", report.vars.join(", "));
                if let Some(n) = &report.scope_node {
                    println!("Scope node: {n}");
                }
                if let Some(w) = &report.scope_when {
                    println!("Scope filter: {w}");
                }
                match report.cartesian_total {
                    Some(cart) => println!(
                        "Reachable combinations: {} / {} static Cartesian ({} pruned unreachable, truncated: {})",
                        report.reachable_count,
                        cart,
                        cart.saturating_sub(report.reachable_count as u128),
                        report.truncated
                    ),
                    None => println!(
                        "Reachable combinations: {} (truncated: {})",
                        report.reachable_count, report.truncated
                    ),
                }
                println!();
                for (idx, entry) in report.entries.iter().enumerate() {
                    let steps = entry.trace.len().saturating_sub(1);
                    let path_str = if entry.trace.len() <= 1 {
                        "<init>".to_string()
                    } else {
                        entry.trace[1..]
                            .iter()
                            .map(|s| s.action.as_str())
                            .collect::<Vec<_>>()
                            .join(" -> ")
                    };
                    println!(
                        "  {:>3}. ({})  [{} step(s), replayed: {}]  {}",
                        idx + 1,
                        entry.tuple.join(", "),
                        steps,
                        entry.trace_replayed,
                        path_str
                    );
                }
            }
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::from(1)
        }
    }
}
