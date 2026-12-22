//! `jaquay graph`: deterministic NavMap, Dialogue, Action, and Counterexample graph export
//! in Mermaid, Graphviz DOT, standalone Mermaid-style SVG, and zero-dependency interactive HTML.

mod html;
mod mermaid;
mod profiler;
mod svg;

pub use html::render_html;
pub use mermaid::{render_dot, render_mermaid};
pub use profiler::{ProfilerOptions, build_narrative_profile};
pub use svg::render_svg;

use jaquay_checker::{CheckConfig, CheckReport, PolicyKind, PropertyReport, Verdict, check_program};
use jaquay_ir::{CompiledProgram, DialogueInstr};
use std::collections::BTreeSet;
use std::fs;
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum GraphFormat {
    Mermaid,
    Dot,
    Html,
    Svg,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum DialogueEdgeKind {
    Jump,
    Detour,
    DoAction,
}

impl DialogueEdgeKind {
    pub(super) fn label(self) -> &'static str {
        match self {
            DialogueEdgeKind::Jump => "jump",
            DialogueEdgeKind::Detour => "detour",
            DialogueEdgeKind::DoAction => "do",
        }
    }
}

pub fn run_graph(
    ast: &jaquay_lang::Program,
    compiled: &CompiledProgram,
    path: &str,
    flags: &[String],
) -> ExitCode {
    let mut format = GraphFormat::Mermaid;
    let mut highlight_failure: Option<String> = None;
    let mut max_states: usize = 100_000;
    let mut out_path: Option<String> = None;
    let mut vars_raw: Option<String> = None;
    let mut policy = PolicyKind::Uniform;
    let mut when_raw: Option<String> = None;
    let mut epsilon: f64 = 1e-9;

    let mut i = 0;
    while i < flags.len() {
        match flags[i].as_str() {
            "--format" => {
                i += 1;
                match flags.get(i).map(|s| s.as_str()) {
                    Some("mermaid") => format = GraphFormat::Mermaid,
                    Some("dot") => format = GraphFormat::Dot,
                    Some("html") => format = GraphFormat::Html,
                    Some("svg") => format = GraphFormat::Svg,
                    Some(other) => {
                        eprintln!(
                            "error: unknown --format '{other}' (expected mermaid, dot, html, or svg)"
                        );
                        return ExitCode::from(2);
                    }
                    None => {
                        eprintln!("error: --format expects mermaid, dot, html, or svg");
                        return ExitCode::from(2);
                    }
                }
            }
            "--highlight-failure" => {
                i += 1;
                let Some(prop) = flags.get(i) else {
                    eprintln!("error: --highlight-failure expects a property name");
                    return ExitCode::from(2);
                };
                highlight_failure = Some(prop.clone());
            }
            "--max-states" => {
                i += 1;
                if let Some(v) = flags.get(i).and_then(|s| s.parse().ok()) {
                    max_states = v;
                } else {
                    eprintln!("error: --max-states expects an integer");
                    return ExitCode::from(2);
                }
            }
            "--out" => {
                i += 1;
                let Some(p) = flags.get(i) else {
                    eprintln!("error: --out expects a destination file path");
                    return ExitCode::from(2);
                };
                out_path = Some(p.clone());
            }
            "--vars" => {
                i += 1;
                let Some(v) = flags.get(i) else {
                    eprintln!("error: --vars expects a comma-separated list of variables");
                    return ExitCode::from(2);
                };
                vars_raw = Some(v.clone());
            }
            "--policy" => {
                i += 1;
                match flags.get(i).map(|s| s.as_str()) {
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
            "--when" => {
                i += 1;
                let Some(w) = flags.get(i) else {
                    eprintln!("error: --when expects a boolean expression");
                    return ExitCode::from(2);
                };
                when_raw = Some(w.clone());
            }
            "--eps" => {
                i += 1;
                match flags.get(i).and_then(|s| s.parse::<f64>().ok()) {
                    Some(v) if v.is_finite() && v > 0.0 => epsilon = v,
                    _ => {
                        eprintln!("error: --eps expects a positive finite number");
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

    let vars_opt: Option<Vec<String>> = vars_raw.map(|vs| {
        vs.split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect()
    });
    let when_expr = match &when_raw {
        Some(wsrc) => match crate::compile_cli_bool_expr(ast, "--when", wsrc) {
            Ok(e) => Some(e),
            Err(msg) => {
                eprintln!("error: {msg}");
                return ExitCode::from(2);
            }
        },
        None => None,
    };

    let report = check_program(compiled, CheckConfig { max_states });

    // Fail-closed validation of --highlight-failure: never fabricate a trace or accept a passing
    // or bounded-unknown property.
    let highlighted: Option<&PropertyReport> = if let Some(ref prop_name) = highlight_failure {
        let Some(prop) = find_property(&report, prop_name) else {
            let available: Vec<&str> = report
                .runtime_errors
                .iter()
                .chain(report.properties.iter())
                .map(|p| p.name.as_str())
                .collect();
            eprintln!(
                "error: property '{prop_name}' not found in '{path}' (available: {})",
                if available.is_empty() {
                    "none".to_string()
                } else {
                    available.join(", ")
                }
            );
            return ExitCode::from(2);
        };
        match prop.verdict {
            Verdict::Fail => Some(prop),
            Verdict::Pass => {
                eprintln!(
                    "error: property '{}' ({}) PASSED — no failure counterexample to highlight",
                    prop.name, prop.kind
                );
                return ExitCode::from(1);
            }
            Verdict::BoundedUnknown => {
                eprintln!(
                    "error: property '{}' ({}) is BOUNDED/UNKNOWN (max_states={}) — no failure counterexample to highlight",
                    prop.name, prop.kind, report.max_states
                );
                return ExitCode::from(1);
            }
            Verdict::UnsupportedInSlice | Verdict::UnsupportedInSymbolic => {
                eprintln!(
                    "error: property '{}' ({}) is {:?} — no failure counterexample to highlight",
                    prop.name, prop.kind, prop.verdict
                );
                return ExitCode::from(1);
            }
        }
    } else {
        None
    };

    let output = match format {
        GraphFormat::Mermaid => render_mermaid(compiled, &report, highlighted),
        GraphFormat::Dot => render_dot(compiled, &report, highlighted),
        GraphFormat::Html => {
            let prof_opts = ProfilerOptions {
                vars: vars_opt,
                policy,
                when_expr,
                when_display: when_raw,
                max_states,
                epsilon,
            };
            let profile = match build_narrative_profile(compiled, &report, &prof_opts) {
                Ok(p) => p,
                Err(e) => {
                    eprintln!("error: {e}");
                    return ExitCode::from(2);
                }
            };
            render_html(compiled, path, &report, highlighted, &profile)
        }
        GraphFormat::Svg => render_svg(compiled, path, &report, highlighted),
    };

    if let Some(dest) = out_path {
        if let Err(e) = fs::write(&dest, &output) {
            eprintln!("error: failed to write '{dest}': {e}");
            return ExitCode::from(2);
        }
        println!("Wrote {} graph to {dest}", format_name(format));
    } else {
        print!("{output}");
    }

    ExitCode::SUCCESS
}

pub(super) fn format_name(f: GraphFormat) -> &'static str {
    match f {
        GraphFormat::Mermaid => "Mermaid",
        GraphFormat::Dot => "Graphviz DOT",
        GraphFormat::Html => "interactive HTML",
        GraphFormat::Svg => "NavMap SVG",
    }
}

pub(super) fn find_property<'a>(report: &'a CheckReport, name: &str) -> Option<&'a PropertyReport> {
    report
        .runtime_errors
        .iter()
        .chain(report.properties.iter())
        .find(|p| p.name == name)
}

pub(super) fn collect_dialogue_edges(prog: &CompiledProgram) -> Vec<(u16, DialogueEdgeKind, u16)> {
    let mut set: BTreeSet<(u16, DialogueEdgeKind, u16)> = BTreeSet::new();
    for node in &prog.nodes {
        for instr in &node.instrs {
            match instr {
                DialogueInstr::JumpNode(target) => {
                    set.insert((node.id, DialogueEdgeKind::Jump, *target));
                }
                DialogueInstr::DetourNode { target_node, .. } => {
                    set.insert((node.id, DialogueEdgeKind::Detour, *target_node));
                }
                DialogueInstr::DoAction(aid) | DialogueInstr::DoActionWith { action_id: aid, .. } => {
                    set.insert((node.id, DialogueEdgeKind::DoAction, *aid));
                }
                _ => {}
            }
        }
    }
    set.into_iter().collect()
}

pub(super) fn action_unreachable_status(act_name: &str, unreachable_actions: &[String]) -> (bool, Vec<String>) {
    let mut dead_whole = false;
    let mut dead_branches = Vec::new();
    let prefix = format!("{act_name}::");
    for item in unreachable_actions {
        if item == act_name {
            dead_whole = true;
        } else if let Some(br) = item.strip_prefix(&prefix) {
            dead_branches.push(br.to_string());
        }
    }
    (dead_whole, dead_branches)
}

pub(super) fn escape_mermaid(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("#quot;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '&' => out.push_str("&amp;"),
            '\n' | '\r' => out.push(' '),
            other => out.push(other),
        }
    }
    out
}

pub(super) fn escape_dot(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => {}
            other => out.push(other),
        }
    }
    out
}

pub fn escape_html(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#39;"),
            other => out.push(other),
        }
    }
    out
}

pub(super) fn escape_json_for_script_tag(json_str: &str) -> String {
    let mut out = String::with_capacity(json_str.len());
    for ch in json_str.chars() {
        match ch {
            '<' => out.push_str("\\u003c"),
            '>' => out.push_str("\\u003e"),
            '&' => out.push_str("\\u0026"),
            '\u{2028}' => out.push_str("\\u2028"),
            '\u{2029}' => out.push_str("\\u2029"),
            other => out.push(other),
        }
    }
    out
}
