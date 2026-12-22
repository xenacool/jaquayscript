//! Mermaid and Graphviz DOT exporters for JaquayScript models.

use super::{
    DialogueEdgeKind, action_unreachable_status, collect_dialogue_edges, escape_dot,
    escape_mermaid,
};
use jaquay_checker::{CheckReport, PropertyReport};
use jaquay_codegen::render_expr;
use jaquay_ir::{CompiledProgram, current_region};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Deterministic Mermaid `flowchart TD` export covering NavMap, Dialogue, Actions,
/// unreachable-content styling, and an optional verified counterexample subgraph.
pub fn render_mermaid(
    prog: &CompiledProgram,
    report: &CheckReport,
    highlighted: Option<&PropertyReport>,
) -> String {
    let mut out = String::new();
    let init = prog.initial_state();
    let init_region = current_region(prog, &init);
    let dead_nodes: BTreeSet<&str> = report.unreachable_nodes.iter().map(|s| s.as_str()).collect();

    let _ = writeln!(out, "flowchart TD");
    let _ = writeln!(
        out,
        "    %% JaquayScript Graph: {} states, {} transitions, truncated={}",
        report.states_explored, report.transitions_explored, report.truncated
    );
    let _ = writeln!(
        out,
        "    classDef startRegion stroke:#2563eb,stroke-width:3px;"
    );
    let _ = writeln!(
        out,
        "    classDef unreachable stroke:#dc2626,stroke-dasharray: 5 5;"
    );
    let _ = writeln!(
        out,
        "    classDef hostAction stroke:#7c3aed,stroke-width:2px;"
    );
    let _ = writeln!(
        out,
        "    classDef cxStep fill:#fef2f2,stroke:#dc2626,color:#7f1d1d;"
    );
    let _ = writeln!(
        out,
        "    classDef cxCycle fill:#fffbeb,stroke:#d97706,color:#78350f;"
    );
    let _ = writeln!(out);

    // 1. NavMap subgraph
    let _ = writeln!(out, "    subgraph NavMap[\"NavMap Topology\"]");
    for (idx, region) in prog.regions.iter().enumerate() {
        let label = if init_region == Some(idx as u16) {
            format!("{} (start)", region)
        } else {
            region.clone()
        };
        let _ = writeln!(out, "        reg_{idx}[\"{}\"]", escape_mermaid(&label));
    }
    for edge in &prog.nav_edges {
        let guard = render_expr(prog, &edge.guard);
        if guard == "true" {
            let _ = writeln!(out, "        reg_{} --> reg_{}", edge.from, edge.to);
        } else {
            let _ = writeln!(
                out,
                "        reg_{} -->|\"{}\"| reg_{}",
                edge.from,
                escape_mermaid(&guard),
                edge.to
            );
        }
    }
    let _ = writeln!(out, "    end");
    if let Some(r) = init_region {
        let _ = writeln!(out, "    class reg_{r} startRegion;");
    }
    let _ = writeln!(out);

    // 2. Dialogue subgraph
    let _ = writeln!(out, "    subgraph Dialogue[\"Dialogue Nodes\"]");
    for node in &prog.nodes {
        let mut label = node.title.clone();
        if let Some(loc) = node.location {
            let _ = write!(label, " @ {}", prog.regions[loc as usize]);
        }
        if dead_nodes.contains(node.title.as_str()) {
            label.push_str(" [UNREACHABLE]");
        }
        let _ = writeln!(
            out,
            "        dlg_{}([\"{}\"])",
            node.id,
            escape_mermaid(&label)
        );
    }
    let dlg_edges = collect_dialogue_edges(prog);
    for (from, kind, to) in &dlg_edges {
        match kind {
            DialogueEdgeKind::Jump => {
                let _ = writeln!(out, "        dlg_{from} -->|\"jump\"| dlg_{to}");
            }
            DialogueEdgeKind::Detour => {
                let _ = writeln!(out, "        dlg_{from} -.->|\"detour\"| dlg_{to}");
            }
            DialogueEdgeKind::DoAction => {}
        }
    }
    let _ = writeln!(out, "    end");
    for node in &prog.nodes {
        if dead_nodes.contains(node.title.as_str()) {
            let _ = writeln!(out, "    class dlg_{} unreachable;", node.id);
        }
    }
    let _ = writeln!(out);

    // 3. Actions subgraph
    let _ = writeln!(out, "    subgraph Actions[\"World & Host Actions\"]");
    for act in &prog.actions {
        let (dead_whole, dead_branches) =
            action_unreachable_status(&act.name, &report.unreachable_actions);
        let mut label = if act.is_host {
            format!("host {}", act.name)
        } else {
            act.name.clone()
        };
        if dead_whole {
            label.push_str(" [UNREACHABLE]");
        } else if !dead_branches.is_empty() {
            let _ = write!(label, " [dead branches: {}]", dead_branches.join(", "));
        }
        let _ = writeln!(
            out,
            "        act_{}{{\"{}\"}}",
            act.id,
            escape_mermaid(&label)
        );
    }
    let _ = writeln!(out, "    end");
    for act in &prog.actions {
        let (dead_whole, _) = action_unreachable_status(&act.name, &report.unreachable_actions);
        if dead_whole {
            let _ = writeln!(out, "    class act_{} unreachable;", act.id);
        } else if act.is_host {
            let _ = writeln!(out, "    class act_{} hostAction;", act.id);
        }
    }

    // Cross-subgraph links: Dialogue location & <<do Action>>
    let mut cross_links = Vec::new();
    for node in &prog.nodes {
        if let Some(loc) = node.location {
            cross_links.push(format!("    dlg_{} -.->|\"at\"| reg_{loc}", node.id));
        }
    }
    for (from, kind, to) in &dlg_edges {
        if *kind == DialogueEdgeKind::DoAction {
            cross_links.push(format!("    dlg_{from} -->|\"do\"| act_{to}"));
        }
    }
    if !cross_links.is_empty() {
        let _ = writeln!(out);
        for line in cross_links {
            let _ = writeln!(out, "{line}");
        }
    }

    // 4. Optional Counterexample subgraph
    if let Some(prop) = highlighted {
        let _ = writeln!(out);
        let title = format!("Counterexample: {} ({})", prop.name, prop.kind);
        let _ = writeln!(out, "    subgraph Counterexample[\"{}\"]", escape_mermaid(&title));
        for (idx, step) in prop.trace.iter().enumerate() {
            let label = format!("#{idx}: {}", step.action);
            let _ = writeln!(out, "        cx_{idx}[\"{}\"]", escape_mermaid(&label));
            if idx > 0 {
                let _ = writeln!(out, "        cx_{} --> cx_{idx}", idx - 1);
            }
        }
        let stem_len = prop.trace.len();
        for (cidx, step) in prop.cycle.iter().enumerate() {
            let label = format!("cycle #{cidx}: {}", step.action);
            let _ = writeln!(out, "        cxc_{cidx}[\"{}\"]", escape_mermaid(&label));
            if cidx == 0 {
                if stem_len > 0 {
                    let _ = writeln!(out, "        cx_{} --> cxc_0", stem_len - 1);
                }
            } else {
                let _ = writeln!(out, "        cxc_{} --> cxc_{cidx}", cidx - 1);
            }
        }
        if !prop.cycle.is_empty() {
            let last = prop.cycle.len() - 1;
            let _ = writeln!(out, "        cxc_{last} -.->|\"repeats\"| cxc_0");
        }
        let _ = writeln!(out, "    end");
        for idx in 0..prop.trace.len() {
            let _ = writeln!(out, "    class cx_{idx} cxStep;");
        }
        for cidx in 0..prop.cycle.len() {
            let _ = writeln!(out, "    class cxc_{cidx} cxCycle;");
        }
    }

    out
}

/// Deterministic Graphviz DOT `digraph` export.
pub fn render_dot(
    prog: &CompiledProgram,
    report: &CheckReport,
    highlighted: Option<&PropertyReport>,
) -> String {
    let mut out = String::new();
    let init = prog.initial_state();
    let init_region = current_region(prog, &init);
    let dead_nodes: BTreeSet<&str> = report.unreachable_nodes.iter().map(|s| s.as_str()).collect();

    let _ = writeln!(out, "digraph jaquay {{");
    let _ = writeln!(out, "  rankdir=TB;");
    let _ = writeln!(out, "  node [fontname=\"Helvetica\"];");
    let _ = writeln!(out, "  edge [fontname=\"Helvetica\"];");
    let _ = writeln!(
        out,
        "  // states_explored={}, transitions_explored={}, truncated={}",
        report.states_explored, report.transitions_explored, report.truncated
    );
    let _ = writeln!(out);

    // 1. NavMap cluster
    let _ = writeln!(out, "  subgraph cluster_navmap {{");
    let _ = writeln!(out, "    label=\"NavMap Topology\";");
    let _ = writeln!(out, "    style=rounded;");
    for (idx, region) in prog.regions.iter().enumerate() {
        let (label, extra) = if init_region == Some(idx as u16) {
            (format!("{region} (start)"), ", penwidth=2.5, color=\"#2563eb\"")
        } else {
            (region.clone(), "")
        };
        let _ = writeln!(
            out,
            "    reg_{idx} [shape=box, style=rounded, label=\"{}\"{extra}];",
            escape_dot(&label)
        );
    }
    for edge in &prog.nav_edges {
        let guard = render_expr(prog, &edge.guard);
        if guard == "true" {
            let _ = writeln!(out, "    reg_{} -> reg_{};", edge.from, edge.to);
        } else {
            let _ = writeln!(
                out,
                "    reg_{} -> reg_{} [label=\"{}\"];",
                edge.from,
                edge.to,
                escape_dot(&guard)
            );
        }
    }
    let _ = writeln!(out, "  }}");
    let _ = writeln!(out);

    // 2. Dialogue cluster
    let _ = writeln!(out, "  subgraph cluster_dialogue {{");
    let _ = writeln!(out, "    label=\"Dialogue Nodes\";");
    let _ = writeln!(out, "    style=rounded;");
    for node in &prog.nodes {
        let is_dead = dead_nodes.contains(node.title.as_str());
        let mut label = node.title.clone();
        if let Some(loc) = node.location {
            let _ = write!(label, "\\n@ {}", prog.regions[loc as usize]);
        }
        if is_dead {
            label.push_str("\\n[UNREACHABLE]");
        }
        let style = if is_dead {
            "style=dashed, color=\"#dc2626\""
        } else {
            "style=solid"
        };
        let _ = writeln!(
            out,
            "    dlg_{} [shape=ellipse, {style}, label=\"{}\"];",
            node.id,
            escape_dot(&label)
        );
    }
    let dlg_edges = collect_dialogue_edges(prog);
    for (from, kind, to) in &dlg_edges {
        match kind {
            DialogueEdgeKind::Jump => {
                let _ = writeln!(out, "    dlg_{from} -> dlg_{to} [label=\"jump\"];");
            }
            DialogueEdgeKind::Detour => {
                let _ = writeln!(
                    out,
                    "    dlg_{from} -> dlg_{to} [label=\"detour\", style=dashed];"
                );
            }
            DialogueEdgeKind::DoAction => {}
        }
    }
    let _ = writeln!(out, "  }}");
    let _ = writeln!(out);

    // 3. Actions cluster
    let _ = writeln!(out, "  subgraph cluster_actions {{");
    let _ = writeln!(out, "    label=\"World & Host Actions\";");
    let _ = writeln!(out, "    style=rounded;");
    for act in &prog.actions {
        let (dead_whole, dead_branches) =
            action_unreachable_status(&act.name, &report.unreachable_actions);
        let mut label = if act.is_host {
            format!("host {}", act.name)
        } else {
            act.name.clone()
        };
        if dead_whole {
            label.push_str("\\n[UNREACHABLE]");
        } else if !dead_branches.is_empty() {
            let _ = write!(label, "\\n[dead: {}]", dead_branches.join(", "));
        }
        let attrs = if dead_whole {
            "style=dashed, color=\"#dc2626\""
        } else if act.is_host {
            "style=bold, color=\"#7c3aed\""
        } else {
            "style=solid"
        };
        let _ = writeln!(
            out,
            "    act_{} [shape=diamond, {attrs}, label=\"{}\"];",
            act.id,
            escape_dot(&label)
        );
    }
    let _ = writeln!(out, "  }}");

    // Cross-cluster links
    for node in &prog.nodes {
        if let Some(loc) = node.location {
            let _ = writeln!(
                out,
                "  dlg_{} -> reg_{loc} [label=\"at\", style=dotted];",
                node.id
            );
        }
    }
    for (from, kind, to) in &dlg_edges {
        if *kind == DialogueEdgeKind::DoAction {
            let _ = writeln!(
                out,
                "  dlg_{from} -> act_{to} [label=\"{}\"];",
                kind.label()
            );
        }
    }

    // 4. Optional Counterexample cluster
    if let Some(prop) = highlighted {
        let _ = writeln!(out);
        let _ = writeln!(out, "  subgraph cluster_counterexample {{");
        let _ = writeln!(
            out,
            "    label=\"Counterexample: {} ({})\";",
            escape_dot(&prop.name),
            escape_dot(&prop.kind)
        );
        let _ = writeln!(out, "    color=\"#dc2626\";");
        for (idx, step) in prop.trace.iter().enumerate() {
            let label = format!("#{idx}: {}", step.action);
            let _ = writeln!(
                out,
                "    cx_{idx} [shape=box, style=filled, fillcolor=\"#fef2f2\", color=\"#dc2626\", label=\"{}\"];",
                escape_dot(&label)
            );
            if idx > 0 {
                let _ = writeln!(out, "    cx_{} -> cx_{idx} [color=\"#dc2626\"];", idx - 1);
            }
        }
        let stem_len = prop.trace.len();
        for (cidx, step) in prop.cycle.iter().enumerate() {
            let label = format!("cycle #{cidx}: {}", step.action);
            let _ = writeln!(
                out,
                "    cxc_{cidx} [shape=box, style=filled, fillcolor=\"#fffbeb\", color=\"#d97706\", label=\"{}\"];",
                escape_dot(&label)
            );
            if cidx == 0 {
                if stem_len > 0 {
                    let _ = writeln!(out, "    cx_{} -> cxc_0 [color=\"#d97706\"];", stem_len - 1);
                }
            } else {
                let _ = writeln!(
                    out,
                    "    cxc_{} -> cxc_{cidx} [color=\"#d97706\"];",
                    cidx - 1
                );
            }
        }
        if !prop.cycle.is_empty() {
            let last = prop.cycle.len() - 1;
            let _ = writeln!(
                out,
                "    cxc_{last} -> cxc_0 [label=\"repeats\", style=dashed, color=\"#d97706\"];"
            );
        }
        let _ = writeln!(out, "  }}");
    }

    let _ = writeln!(out, "}}");
    out
}

