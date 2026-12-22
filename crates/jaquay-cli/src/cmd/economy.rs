use crate::cmd::{compile_cli_bool_expr, format_trace_inline};
use jaquay_checker::{
    EconomyConfig, EconomyOverrides, EconomyReport, SpendSoftlockKind, audit_economy,
    extract_no_softlock_goal,
};
use jaquay_ir::{CompiledProgram, IrExpr, IrProperty};
use jaquay_lang::Program;
use std::process::ExitCode;

fn parse_csv_list(raw: &str) -> Vec<String> {
    raw.split(',')
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(ToOwned::to_owned)
        .collect()
}

pub fn run_economy(
    ast: &Program,
    compiled: &CompiledProgram,
    path: &str,
    args: &[String],
) -> ExitCode {
    let mut max_states = 100_000usize;
    let mut strict = false;
    let mut json_out = false;
    let mut resources_raw: Option<String> = None;
    let mut targets_raw: Option<String> = None;
    let mut key_items_raw: Option<String> = None;
    let mut loadouts_raw: Option<String> = None;
    let mut i = 0;

    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--strict" => strict = true,
            "--resources" => {
                i += 1;
                let Some(v) = args.get(i) else {
                    eprintln!("error: --resources expects a comma-separated list of integer variables");
                    return ExitCode::from(2);
                };
                resources_raw = Some(v.clone());
            }
            "--targets" => {
                i += 1;
                let Some(t) = args.get(i) else {
                    eprintln!("error: --targets expects a comma-separated list of properties, tags, or boolean expressions");
                    return ExitCode::from(2);
                };
                targets_raw = Some(t.clone());
            }
            "--key-items" => {
                i += 1;
                let Some(k) = args.get(i) else {
                    eprintln!("error: --key-items expects a comma-separated list of `var` or `var::Variant` items");
                    return ExitCode::from(2);
                };
                key_items_raw = Some(k.clone());
            }
            "--loadouts" => {
                i += 1;
                let Some(l) = args.get(i) else {
                    eprintln!("error: --loadouts expects a comma-separated list of `set<Enum>` variables");
                    return ExitCode::from(2);
                };
                loadouts_raw = Some(l.clone());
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

    let resources = if let Some(raw) = resources_raw {
        let list = parse_csv_list(&raw);
        if list.is_empty() {
            eprintln!("error: --resources resolved to an empty list");
            return ExitCode::from(2);
        }
        Some(list)
    } else {
        None
    };

    let key_items = if let Some(raw) = key_items_raw {
        let list = parse_csv_list(&raw);
        if list.is_empty() {
            eprintln!("error: --key-items resolved to an empty list");
            return ExitCode::from(2);
        }
        Some(list)
    } else {
        None
    };

    let loadouts = if let Some(raw) = loadouts_raw {
        let list = parse_csv_list(&raw);
        if list.is_empty() {
            eprintln!("error: --loadouts resolved to an empty list");
            return ExitCode::from(2);
        }
        Some(list)
    } else {
        None
    };

    let targets: Option<Vec<(String, IrExpr)>> = if let Some(raw) = targets_raw {
        let mut resolved = Vec::new();
        for item in parse_csv_list(&raw) {
            if let Some(tag) = compiled.tags.iter().find(|t| t.name == item) {
                resolved.push((tag.name.clone(), tag.expr.clone()));
            } else if let Some(IrProperty::Reachable { name, expr }) =
                compiled.properties.iter().find(|p| {
                    matches!(p, IrProperty::Reachable { name, .. } if name == &item)
                })
            {
                resolved.push((name.clone(), expr.clone()));
            } else if let Some(IrProperty::NoSoftlock { name, formula }) =
                compiled.properties.iter().find(|p| {
                    matches!(p, IrProperty::NoSoftlock { name, .. } if name == &item)
                })
            {
                if let Some((goal, _)) = extract_no_softlock_goal(formula) {
                    resolved.push((name.clone(), goal));
                } else {
                    eprintln!("error: no_softlock property '{name}' does not have an extractable goal");
                    return ExitCode::from(2);
                }
            } else {
                match compile_cli_bool_expr(ast, "--targets", &item) {
                    Ok(expr) => resolved.push((item, expr)),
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

    let overrides = EconomyOverrides {
        resources,
        targets,
        key_items,
        loadouts,
    };
    let report = match audit_economy(compiled, EconomyConfig { max_states, strict }, &overrides) {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return ExitCode::from(1);
        }
    };

    if json_out {
        println!(
            "{}",
            serde_json::to_string_pretty(&report).expect("economy report serializes")
        );
    } else {
        print_economy_report(path, &report);
    }

    if report.overall_pass {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}

fn print_economy_report(path: &str, r: &EconomyReport) {
    println!("=== JaquayScript Economy & Consumable Safety Audit: {path} ===");
    println!(
        "States: {} | Truncated: {} | Resources: [{}] | Targets: {}",
        r.states_explored,
        r.truncated,
        r.tracked_resources.join(", "),
        r.audited_targets.len()
    );
    if r.truncated {
        println!(
            "  [BOUNDED_UNKNOWN] Exploration hit max_states; economy safety verdict withheld fail-closed."
        );
        return;
    }

    println!();
    if r.spend_softlocks.is_empty() {
        println!("Spend-softlocks & post-PONR supply traps: 0 found.");
    } else {
        println!(
            "Spend-softlocks & post-PONR supply traps ({}):",
            r.spend_softlocks.len()
        );
        for f in &r.spend_softlocks {
            let tag = match f.kind {
                SpendSoftlockKind::DirectSpendSoftlock => "SPEND_SOFTLOCK",
                SpendSoftlockKind::PostPonrSupplyTrap => "POST_PONR_TRAP",
            };
            let rep = if f.trace_replayed { "verified" } else { "unverified" };
            println!("  [{tag}] {} ({rep})", f.detail);
            println!("    Witness: {}", format_trace_inline(&f.witness_trace));
        }
    }

    println!();
    if r.disposable_key_items.is_empty() {
        println!("Irrecoverable key-item disposal: 0 found.");
    } else {
        println!(
            "Irrecoverable key-item disposal ({}):",
            r.disposable_key_items.len()
        );
        for f in &r.disposable_key_items {
            let rep = if f.trace_replayed { "verified" } else { "unverified" };
            println!("  [KEY_ITEM_LOSS] {} ({rep})", f.detail);
            println!("    Witness: {}", format_trace_inline(&f.witness_trace));
        }
    }

    println!();
    if r.arbitrage_cycles.is_empty() {
        println!("Infinite-arbitrage / positive-delta cycles: 0 found.");
    } else {
        println!(
            "Infinite-arbitrage / positive-delta cycles ({}):",
            r.arbitrage_cycles.len()
        );
        for c in &r.arbitrage_cycles {
            let rep = if c.trace_replayed { "verified" } else { "unverified" };
            println!("  [ARBITRAGE] {} ({rep})", c.detail);
            println!("    Witness: {}", format_trace_inline(&c.witness_trace));
        }
    }

    if !r.loadouts.is_empty() {
        println!();
        println!("Prepared-loadout coverage ({}):", r.loadouts.len());
        for l in &r.loadouts {
            println!(
                "  Loadout `{}` (`set<{}>`, cardinality {}..={}):",
                l.var_name, l.enum_name, l.min_cardinality, l.max_cardinality
            );
            if l.gates.is_empty() {
                println!("    (no world gates guarded by `{}`)", l.var_name);
            } else {
                for g in &l.gates {
                    let badge = if g.has_fallback {
                        "FALLBACK_OK"
                    } else if g.blocks_main_goal {
                        "MANDATORY_MAIN"
                    } else {
                        "MANDATORY"
                    };
                    println!("    [{badge}] {} — {}", g.gate, g.detail);
                }
            }
        }
    }

    println!();
    let verdict = if r.overall_pass { "PASS" } else { "FAIL" };
    println!("Overall economy audit: [{verdict}]");
}
