use jaquay_checker::{PolicyKind, TagReactionKind, TagsConfig, TagsReport, audit_tags};
use jaquay_ir::CompiledProgram;
use std::process::ExitCode;

pub fn run_tags(compiled: &CompiledProgram, path: &str, args: &[String]) -> ExitCode {
    let mut max_states = 100_000usize;
    let mut epsilon = 1e-9f64;
    let mut policy = PolicyKind::Uniform;
    let mut json_out = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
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
                if let Some(n) = args.get(i).and_then(|s| s.parse::<usize>().ok()) {
                    max_states = n;
                } else {
                    eprintln!("error: --max-states expects an integer");
                    return ExitCode::from(2);
                }
            }
            "--eps" => {
                i += 1;
                if let Some(e) = args.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    epsilon = e;
                } else {
                    eprintln!("error: --eps expects a floating-point number in (0, 1)");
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
    let tcfg = TagsConfig {
        max_states,
        epsilon,
        policy,
        ..TagsConfig::default()
    };
    match audit_tags(compiled, tcfg) {
        Ok(report) => {
            if json_out {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&report)
                        .expect("tags report serializes")
                );
            } else {
                print_tags_report(path, &report, max_states);
            }
            if report.truncated {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
        Err(e) => {
            eprintln!("tags error: {e}");
            ExitCode::from(1)
        }
    }
}

fn print_tags_report(path: &str, report: &TagsReport, max_states: usize) {
    println!("=== JaquayScript Named State Predicate (`tag`) Audit: {path} ===");
    println!(
        "Explored: {} states | Policy: {} | Truncated: {}",
        report.states_explored,
        report.policy.as_str(),
        report.truncated
    );
    if report.truncated {
        println!(
            "WARNING: Exploration hit max_states={max_states}; exact [DEAD] and probability claims withheld (fail-closed)."
        );
    }
    if report.tags.is_empty() {
        println!("\nNo `tag` declarations in this program.");
        return;
    }

    println!("\nDeclared tags ({}):", report.tags.len());
    for entry in &report.tags {
        let mut badges = Vec::new();
        if entry.dead {
            badges.push("[DEAD]");
        } else if report.truncated && entry.reachable_states == 0 {
            badges.push("[BOUNDED/UNKNOWN]");
        }
        if entry.zero_reactions {
            badges.push("[UNREACTED]");
        }
        let badge_str = if badges.is_empty() {
            String::new()
        } else {
            format!(" {}", badges.join(" "))
        };
        println!("  tag {} = {}{badge_str}", entry.name, entry.expr);
        let mass_str = match (entry.policy_prob, entry.mdp_min, entry.mdp_max) {
            (Some(pol), Some(mn), Some(mx)) => format!(
                "policy={:6.2}% | MDP=[{:.4}, {:.4}]",
                pol.mid() * 100.0,
                mn.mid(),
                mx.mid()
            ),
            _ => "policy=BOUNDED/UNKNOWN | MDP=BOUNDED/UNKNOWN".to_string(),
        };
        println!(
            "    states: {}/{} ({:.2}%) | {mass_str}",
            entry.reachable_states,
            report.states_explored,
            entry.reachable_fraction * 100.0
        );
        if entry.reacting_nodes.is_empty() {
            println!("    reacting nodes: none");
        } else {
            let formatted: Vec<String> = entry
                .reacting_nodes
                .iter()
                .map(|r| {
                    let amb = if r.ambient { " [ambient]" } else { "" };
                    let kind = match r.kind {
                        TagReactionKind::Direct => "direct",
                        TagReactionKind::Implicit => "implicit",
                    };
                    format!("{}{amb} ({kind})", r.node)
                })
                .collect();
            println!("    reacting nodes: {}", formatted.join(", "));
        }
        if !entry.reacting_interjections.is_empty() {
            let formatted: Vec<String> = entry
                .reacting_interjections
                .iter()
                .map(|r| {
                    let kind = match r.kind {
                        TagReactionKind::Direct => "direct",
                        TagReactionKind::Implicit => "implicit",
                    };
                    let slot = match &r.slot {
                        Some(s) => format!("@{s}"),
                        None => String::new(),
                    };
                    let reach = if r.reachable { "" } else { " [DEAD]" };
                    format!("{} in {}{slot} ({kind}){reach}", r.actor, r.node)
                })
                .collect();
            println!("    companion interjections: {}", formatted.join(", "));
        }
        if !entry.witness_trace.is_empty() {
            let steps: Vec<&str> = entry
                .witness_trace
                .iter()
                .filter(|s| s.action != "<init>")
                .map(|s| s.action.as_str())
                .collect();
            let trace_str = if steps.is_empty() {
                "<init>".to_string()
            } else {
                steps.join(" -> ")
            };
            let verified = if entry.trace_replayed { "verified" } else { "unverified" };
            println!("    witness ({verified}): {trace_str}");
        }
    }

    if report.tags.len() >= 2 {
        println!("\nPairwise tag co-occurrence matrix (joint reachable state counts):");
        let col_w = report
            .tags
            .iter()
            .map(|t| t.name.len())
            .max()
            .unwrap_or(8)
            .clamp(8, 24);
        print!("  {:width$}", "", width = col_w);
        for t in &report.tags {
            let hdr: String = t.name.chars().take(10).collect();
            print!(" {:>10}", hdr);
        }
        println!();
        let n_tags = report.tags.len();
        let mut grid = vec![vec![0usize; n_tags]; n_tags];
        let mut idx_map = std::collections::HashMap::new();
        for (i, t) in report.tags.iter().enumerate() {
            idx_map.insert(t.name.as_str(), i);
        }
        for pair in &report.cooccurrence {
            if let (Some(&i), Some(&j)) = (idx_map.get(pair.tag_a.as_str()), idx_map.get(pair.tag_b.as_str())) {
                grid[i][j] = pair.both_states;
                grid[j][i] = pair.both_states;
            }
        }
        for (i, t) in report.tags.iter().enumerate() {
            let row_lbl: String = t.name.chars().take(col_w).collect();
            print!("  {:width$}", row_lbl, width = col_w);
            for &cell in grid[i].iter().take(n_tags) {
                print!(" {:>10}", cell);
            }
            println!();
        }
    }
}
