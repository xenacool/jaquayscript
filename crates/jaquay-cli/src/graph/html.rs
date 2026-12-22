//! Zero-dependency interactive HTML verification report, counterexample player,
//! and narrative profiler (`jaquay graph --format html`, Issue #18).

use super::profiler::NarrativeProfile;
use super::svg::render_navmap_svg;
use super::{
    DialogueEdgeKind, action_unreachable_status, collect_dialogue_edges, escape_html,
    escape_json_for_script_tag, render_dot, render_mermaid,
};
use jaquay_checker::{CheckReport, PropertyReport, TraceStep, Verdict};
use jaquay_codegen::render_expr;
use jaquay_ir::{CompiledProgram, DialogueInstr};
use serde_json::{Value as JsonValue, json};
use std::collections::BTreeSet;
use std::fmt::Write as _;

fn serialize_trace_steps(steps: &[TraceStep]) -> Vec<JsonValue> {
    steps
        .iter()
        .map(|s| {
            json!({
                "action": s.action,
                "state_summary": s.state_summary,
            })
        })
        .collect()
}

/// Standalone, zero-dependency, accessible interactive HTML report, counterexample scrubber,
/// and narrative profiler (heatmap, Sankey flow, clickable 2D/4D matrix, tags & blindspots).
pub fn render_html(
    prog: &CompiledProgram,
    path: &str,
    report: &CheckReport,
    highlighted: Option<&PropertyReport>,
    profile: &NarrativeProfile,
) -> String {
    let mermaid_src = render_mermaid(prog, report, highlighted);
    let dot_src = render_dot(prog, report, highlighted);
    let nav_svg = render_navmap_svg(prog);
    let dead_nodes: BTreeSet<&str> = report.unreachable_nodes.iter().map(|s| s.as_str()).collect();
    let dead_choices: BTreeSet<&str> = report.unreachable_choices.iter().map(|s| s.as_str()).collect();
    let dlg_edges = collect_dialogue_edges(prog);

    let failing_props: Vec<&PropertyReport> = report
        .runtime_errors
        .iter()
        .chain(report.properties.iter())
        .filter(|p| p.verdict == Verdict::Fail)
        .collect();

    let initial_cx_name: Option<String> = highlighted
        .map(|p| p.name.clone())
        .or_else(|| failing_props.first().map(|p| p.name.clone()));

    let start_on_cx = highlighted.is_some();
    let any_truncated = report.truncated || profile.truncated;

    let payload = json!({
        "file": path,
        "overall_pass": report.overall_pass,
        "truncated": any_truncated,
        "max_states": report.max_states,
        "states_explored": report.states_explored,
        "transitions_explored": report.transitions_explored,
        "initial_counterexample": initial_cx_name,
        "counterexamples": failing_props.iter().map(|p| {
            json!({
                "name": p.name,
                "kind": p.kind,
                "detail": p.detail,
                "trace_replayed": p.trace_replayed,
                "trace": serialize_trace_steps(&p.trace),
                "cycle": serialize_trace_steps(&p.cycle),
            })
        }).collect::<Vec<_>>(),
        "profile": profile.to_json(),
    });
    let payload_json = escape_json_for_script_tag(
        &serde_json::to_string(&payload).expect("graph html payload serializes"),
    );

    let mut html = String::with_capacity(32_768);
    let _ = writeln!(html, "<!doctype html>");
    let _ = writeln!(html, "<html lang=\"en\">");
    let _ = writeln!(html, "<head>");
    let _ = writeln!(html, "<meta charset=\"utf-8\">");
    let _ = writeln!(
        html,
        "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">"
    );
    let _ = writeln!(html, "<meta name=\"color-scheme\" content=\"light dark\">");
    let _ = writeln!(
        html,
        "<title>JaquayScript Graph &amp; Profiler — {}</title>",
        escape_html(path)
    );
    let _ = writeln!(html, "<style>");
    html.push_str(HTML_CSS);
    let _ = writeln!(html, "</style>");
    let _ = writeln!(html, "</head>");
    let _ = writeln!(html, "<body>");

    // Header landmark
    let _ = writeln!(html, "<header class=\"page-header\">");
    let _ = writeln!(html, "  <div class=\"container\">");
    let _ = writeln!(
        html,
        "    <h1>JaquayScript Graph &amp; Narrative Profiler: <code>{}</code></h1>",
        escape_html(path)
    );
    let status_cls = if any_truncated {
        "badge warn"
    } else if report.overall_pass {
        "badge pass"
    } else {
        "badge fail"
    };
    let status_text = if any_truncated {
        "BOUNDED / UNKNOWN (FAIL-CLOSED)"
    } else if report.overall_pass {
        "VERIFIED PASS"
    } else {
        "VERIFICATION FAILED"
    };
    let _ = writeln!(html, "    <div class=\"meta-row\">");
    let _ = writeln!(html, "      <span class=\"{status_cls}\">{status_text}</span>");
    let _ = writeln!(
        html,
        "      <span class=\"meta-chip\">States: <strong>{}</strong></span>",
        report.states_explored
    );
    let _ = writeln!(
        html,
        "      <span class=\"meta-chip\">Transitions: <strong>{}</strong></span>",
        report.transitions_explored
    );
    let _ = writeln!(
        html,
        "      <span class=\"meta-chip\">Policy: <strong>{}</strong></span>",
        escape_html(&profile.policy)
    );
    let _ = writeln!(
        html,
        "      <span class=\"meta-chip\">Assumptions: <strong>{}</strong></span>",
        report.assumptions.len()
    );
    let _ = writeln!(
        html,
        "      <span class=\"meta-chip\">Budget: <strong>{}</strong></span>",
        report.max_states
    );
    let _ = writeln!(html, "    </div>");

    if any_truncated {
        let _ = writeln!(
            html,
            "    <p class=\"banner warn\" role=\"status\"><strong>Bounded exploration:</strong> state budget ({}) reached before exhausting the reachable state space. Universal safety/liveness properties fail closed as <code>BoundedUnknown</code> and profiler probabilities reflect only the explored prefix.</p>",
            report.max_states
        );
    }
    if let Some(prop) = highlighted {
        let _ = writeln!(
            html,
            "    <p class=\"banner fail\" role=\"status\"><strong>Highlighted Counterexample:</strong> <code>{}</code> ({}) — {}</p>",
            escape_html(&prop.name),
            escape_html(&prop.kind),
            escape_html(&prop.detail)
        );
    }
    let _ = writeln!(html, "  </div>");
    let _ = writeln!(html, "</header>");

    // Main landmark with accessible tablist
    let _ = writeln!(html, "<main class=\"container\">");
    let _ = writeln!(html, "  <div class=\"tabs\">");
    let _ = writeln!(
        html,
        "    <div class=\"tablist\" role=\"tablist\" aria-label=\"Graph and profiler views\">"
    );
    let tabs = [
        ("tab-navmap", "panel-navmap", "NavMap & Heatmap", !start_on_cx),
        ("tab-sankey", "panel-sankey", "Flow (Sankey)", false),
        ("tab-matrix", "panel-matrix", "Matrix Grid", false),
        ("tab-profiler", "panel-profiler", "Tags & Blindspots", false),
        ("tab-dialogue", "panel-dialogue", "Dialogue & Actions", false),
        (
            "tab-verify",
            "panel-verify",
            "Verification & Counterexamples",
            start_on_cx,
        ),
        ("tab-exports", "panel-exports", "Mermaid / DOT Source", false),
    ];
    for (tid, _pid, label, selected) in tabs {
        let sel = if selected { "true" } else { "false" };
        let tabidx = if selected { "0" } else { "-1" };
        let _ = writeln!(
            html,
            "      <button type=\"button\" role=\"tab\" id=\"{tid}\" aria-selected=\"{sel}\" tabindex=\"{tabidx}\">{}</button>",
            escape_html(label)
        );
    }
    let _ = writeln!(html, "    </div>");

    render_panel_navmap(&mut html, prog, profile, &nav_svg, start_on_cx);
    render_panel_sankey(&mut html, profile);
    render_panel_matrix(&mut html, profile);
    render_panel_profiler(&mut html, profile);
    render_panel_dialogue(&mut html, prog, report, &dead_nodes, &dead_choices, &dlg_edges);
    render_panel_verify(
        &mut html,
        report,
        &failing_props,
        initial_cx_name.as_deref(),
        start_on_cx,
    );
    render_panel_exports(&mut html, &mermaid_src, &dot_src);

    let _ = writeln!(html, "  </div>");
    let _ = writeln!(html, "</main>");

    // Native modal <dialog> for Matrix Cell Witness & Copyable Snippets (Modern Web Guidance)
    let _ = writeln!(
        html,
        "<dialog id=\"matrix-cell-dialog\" closedby=\"any\" aria-labelledby=\"matrix-dialog-title\">"
    );
    let _ = writeln!(html, "  <div class=\"dialog-head\">");
    let _ = writeln!(html, "    <h1 id=\"matrix-dialog-title\">Matrix Cell</h1>");
    let _ = writeln!(html, "    <form method=\"dialog\">");
    let _ = writeln!(
        html,
        "      <button type=\"submit\" class=\"action-btn\" value=\"close\" autofocus>Close</button>"
    );
    let _ = writeln!(html, "    </form>");
    let _ = writeln!(html, "  </div>");
    let _ = writeln!(html, "  <div class=\"meta-row\" id=\"matrix-dialog-meta\"></div>");
    let _ = writeln!(html, "  <h2>Minimal Replayed Witness Trace</h2>");
    let _ = writeln!(html, "  <ol id=\"matrix-dialog-trace\" class=\"trace-list\"></ol>");
    let _ = writeln!(html, "  <h2>Copyable <code>&lt;&lt;match&gt;&gt;</code> Arm Snippet</h2>");
    let _ = writeln!(html, "  <span class=\"copy-wrap\">");
    let _ = writeln!(
        html,
        "    <button type=\"button\" class=\"copy-btn\" command=\"--copy\" commandfor=\"matrix-match-snippet\">Copy &lt;&lt;match&gt;&gt; Arm</button>"
    );
    let _ = writeln!(html, "    <span class=\"copy-tip\" role=\"status\"></span>");
    let _ = writeln!(html, "  </span>");
    let _ = writeln!(html, "  <pre><code id=\"matrix-match-snippet\"></code></pre>");
    let _ = writeln!(html, "  <h2>Copyable <code>ambient</code> Node Snippet</h2>");
    let _ = writeln!(html, "  <span class=\"copy-wrap\">");
    let _ = writeln!(
        html,
        "    <button type=\"button\" class=\"copy-btn\" command=\"--copy\" commandfor=\"matrix-ambient-snippet\">Copy ambient Node</button>"
    );
    let _ = writeln!(html, "    <span class=\"copy-tip\" role=\"status\"></span>");
    let _ = writeln!(html, "  </span>");
    let _ = writeln!(html, "  <pre><code id=\"matrix-ambient-snippet\"></code></pre>");
    let _ = writeln!(html, "</dialog>");

    let _ = writeln!(html, "<footer class=\"page-footer\">");
    let _ = writeln!(
        html,
        "  <div class=\"container\">Generated offline by <code>jaquay graph --format html</code> (zero external scripts, stylesheets, or CDN dependencies).</div>"
    );
    let _ = writeln!(html, "</footer>");

    let _ = writeln!(
        html,
        "<script id=\"jaquay-graph-data\" type=\"application/json\">{payload_json}</script>"
    );
    let _ = writeln!(html, "<script>");
    html.push_str(HTML_JS);
    let _ = writeln!(html, "</script>");
    let _ = writeln!(html, "</body>");
    let _ = writeln!(html, "</html>");

    html
}

const HTML_CSS: &str = include_str!("graph.css");
const HTML_JS: &str = include_str!("graph.js");

fn render_panel_navmap(
    html: &mut String,
    prog: &CompiledProgram,
    profile: &NarrativeProfile,
    nav_svg: &str,
    start_on_cx: bool,
) {
    // -----------------------------------------------------------------------
    // Panel 1: NavMap & Reactivity Heatmap
    // -----------------------------------------------------------------------
    let p1_hidden = if start_on_cx {
        " hidden=\"until-found\""
    } else {
        ""
    };
    let _ = writeln!(
        html,
        "    <div role=\"tabpanel\" id=\"panel-navmap\" aria-labelledby=\"tab-navmap\"{p1_hidden}>"
    );
    let _ = writeln!(html, "      <div class=\"panel-inner\">");
    let _ = writeln!(html, "        <div class=\"section-head\">");
    let _ = writeln!(html, "          <h2>NavMap Topology &amp; Reactivity Heatmap</h2>");
    let _ = writeln!(
        html,
        "          <div class=\"segmented\" role=\"group\" aria-label=\"Heatmap metric\">"
    );
    let _ = writeln!(
        html,
        "            <button type=\"button\" class=\"seg-btn\" data-hm-metric=\"visit_mass\" aria-pressed=\"true\">Visit Mass</button>"
    );
    let _ = writeln!(
        html,
        "            <button type=\"button\" class=\"seg-btn\" data-hm-metric=\"wildcard\" aria-pressed=\"false\">Wildcard Absorption</button>"
    );
    let _ = writeln!(
        html,
        "            <button type=\"button\" class=\"seg-btn\" data-hm-metric=\"entropy\" aria-pressed=\"false\">Unobserved Entropy</button>"
    );
    let _ = writeln!(html, "          </div>");
    let _ = writeln!(html, "        </div>");

    let _ = writeln!(html, "        <figure class=\"diagram-card\">");
    let _ = writeln!(html, "          <div id=\"heatmap-svg-host\">");
    html.push_str(nav_svg);
    let _ = writeln!(html, "          </div>");
    let _ = writeln!(
        html,
        "          <div class=\"heatmap-legend\" aria-label=\"Heatmap scale\"><span>Low</span><span class=\"legend-ramp\" id=\"hm-ramp\"></span><span>High</span><span id=\"hm-legend-label\" class=\"muted\">Region Visit Mass (exact SIVI policy hit %)</span></div>"
    );
    let _ = writeln!(
        html,
        "          <div class=\"inspector-bar\" id=\"hm-inspector\" aria-live=\"polite\">Hover or focus any region in the NavMap to inspect visit mass, wildcard pressure, and top unused active variables.</div>"
    );
    let _ = writeln!(
        html,
        "          <figcaption>Solid arrows: unconditional edges (<code>when true</code>); dashed arrows: guarded edges. Region shading reflects the selected reactivity metric alongside explicit numeric badges.</figcaption>"
    );
    let _ = writeln!(html, "        </figure>");

    // Jaquaying Spatial Topology Linter card & badges (Issue #27)
    if let Some(topo) = &profile.topology {
        let status_cls = if topo.strict_pass {
            "badge-pass"
        } else if topo.overall_pass {
            "badge-warn"
        } else {
            "badge-fail"
        };
        let status_lbl = if topo.strict_pass {
            "PASS"
        } else if topo.overall_pass {
            "PASS (ADVISORY)"
        } else {
            "LINT FAIL"
        };
        let min_cut_summary = topo
            .entry_vectors
            .iter()
            .map(|ev| format!("{}→{}: cut {}/{}", ev.entrance, ev.goal, ev.min_vertex_cut, ev.min_edge_cut))
            .collect::<Vec<_>>()
            .join("; ");
        let _ = writeln!(html, "        <h3>Jaquaying Spatial Topology Linter</h3>");
        let _ = writeln!(html, "        <div class=\"card\" id=\"jaquaying-topology-card\">");
        let _ = writeln!(
            html,
            "          <div class=\"pill-row\"><span class=\"badge {status_cls}\">{status_lbl}</span> <span class=\"pill\">Cyclomatic (E-V+2C): <strong>{}</strong></span> <span class=\"pill\">Cycle Rank: <strong>{}</strong></span> <span class=\"pill\">Anchor Loopbacks: <strong>{}</strong></span> <span class=\"pill\">Gated Edges: <strong>{}</strong></span> <span class=\"pill\">One-Way: <strong>{}</strong></span>{}</div>",
            topo.cyclomatic_complexity,
            topo.cycle_rank,
            topo.anchor_loopbacks,
            topo.num_gated_edges,
            topo.num_one_way_edges,
            if min_cut_summary.is_empty() {
                String::new()
            } else {
                format!(" <span class=\"pill\">Min-Cut (V/E): <strong>{}</strong></span>", escape_html(&min_cut_summary))
            }
        );
        if !topo.shortcuts.is_empty() || !topo.spatial_var_deltas.is_empty() || !topo.findings.is_empty() {
            let _ = writeln!(html, "          <ul class=\"muted\" style=\"margin:0.6rem 0 0 1.2rem;font-size:0.9rem;\">");
            for sc in &topo.shortcuts {
                let arrow = if sc.is_bidirectional_pair { "&lt;-&gt;" } else { "-&gt;" };
                let detour = match (sc.hops_without_shortcut, sc.hops_saved) {
                    (Some(d), Some(saved)) => format!("detour {d}, saves {saved} hop(s)"),
                    _ => "progression gate".into(),
                };
                let _ = writeln!(
                    html,
                    "            <li>Shortcut <code>{} {arrow} {}</code> [{}]: {}</li>",
                    escape_html(&sc.from),
                    escape_html(&sc.to),
                    escape_html(&sc.classification),
                    escape_html(&detour)
                );
            }
            for sv in &topo.spatial_var_deltas {
                let _ = writeln!(
                    html,
                    "            <li>Spatial var <code>{}</code>: {}</li>",
                    escape_html(&sv.var_name),
                    escape_html(&sv.detail)
                );
            }
            for f in &topo.findings {
                let _ = writeln!(
                    html,
                    "            <li><strong>[{}]</strong> ({}) {}</li>",
                    escape_html(&f.code),
                    escape_html(&f.subject),
                    escape_html(&f.detail)
                );
            }
            let _ = writeln!(html, "          </ul>");
        }
        let _ = writeln!(html, "        </div>");
    }

    // Per-node reactivity heatmap table
    if !profile.nodes.is_empty() {
        let _ = writeln!(html, "        <h3>Dialogue Node Reactivity Heatmap</h3>");
        let _ = writeln!(html, "        <div class=\"table-wrap\">");
        let _ = writeln!(html, "          <table>");
        let _ = writeln!(
            html,
            "            <caption>Per-dialogue-node visit mass, unobserved world entropy, wildcard absorption, and unused active variables</caption>"
        );
        let _ = writeln!(
            html,
            "            <thead><tr><th scope=\"col\">Node</th><th scope=\"col\">Location</th><th scope=\"col\">Visit Mass</th><th scope=\"col\">Unobserved Entropy</th><th scope=\"col\">Wildcard Pressure</th><th scope=\"col\">Top Unused Active Vars</th></tr></thead>"
        );
        let _ = writeln!(html, "            <tbody>");
        for nr in &profile.nodes {
            let amb = if nr.ambient {
                " <span class=\"badge info\">ambient</span>"
            } else {
                ""
            };
            let loc = nr.location.as_deref().unwrap_or("—");
            let vm_pct = (nr.visit_mass * 100.0).clamp(0.0, 100.0);
            let wc_pct = (nr.wildcard_absorption_ratio * 100.0).clamp(0.0, 100.0);
            let unused = if nr.unused_active_vars.is_empty() {
                "—".to_string()
            } else {
                escape_html(&nr.unused_active_vars.join(", "))
            };
            let _ = writeln!(
                html,
                "              <tr><td><code>{}</code>{amb}</td><td><code>{}</code></td><td><div class=\"bar-cell\"><span class=\"bar-fill accent\" style=\"width:{vm_pct:.1}%\"></span><span>{vm_pct:.1}%</span></div></td><td>{:.2} bits</td><td><div class=\"bar-cell\"><span class=\"bar-fill warn\" style=\"width:{wc_pct:.1}%\"></span><span>{wc_pct:.1}%</span></div></td><td>{unused}</td></tr>",
                escape_html(&nr.node),
                escape_html(loc),
                nr.unobserved_entropy_bits
            );
        }
        let _ = writeln!(html, "            </tbody>");
        let _ = writeln!(html, "          </table>");
        let _ = writeln!(html, "        </div>");
    }

    let _ = writeln!(html, "        <h3>NavMap Edges &amp; Guards</h3>");
    let _ = writeln!(html, "        <div class=\"table-wrap\">");
    let _ = writeln!(html, "          <table>");
    let _ = writeln!(html, "            <caption>Directed NavMap edges and guards</caption>");
    let _ = writeln!(
        html,
        "            <thead><tr><th scope=\"col\">From</th><th scope=\"col\">To</th><th scope=\"col\">Guard</th></tr></thead>"
    );
    let _ = writeln!(html, "            <tbody>");
    for edge in &prog.nav_edges {
        let from = &prog.regions[edge.from as usize];
        let to = &prog.regions[edge.to as usize];
        let guard = render_expr(prog, &edge.guard);
        let _ = writeln!(
            html,
            "              <tr><td><code>{}</code></td><td><code>{}</code></td><td><code>{}</code></td></tr>",
            escape_html(from),
            escape_html(to),
            escape_html(&guard)
        );
    }
    if prog.nav_edges.is_empty() {
        let _ = writeln!(
            html,
            "              <tr><td colspan=\"3\">No NavMap edges declared.</td></tr>"
        );
    }
    let _ = writeln!(html, "            </tbody>");
    let _ = writeln!(html, "          </table>");
    let _ = writeln!(html, "        </div>");
    let _ = writeln!(html, "      </div>");
    let _ = writeln!(html, "    </div>");

}

fn render_panel_sankey(html: &mut String, profile: &NarrativeProfile) {
    // -----------------------------------------------------------------------
    // Panel 2: Sankey / Alluvial Flow
    // -----------------------------------------------------------------------
    let _ = writeln!(
        html,
        "    <div role=\"tabpanel\" id=\"panel-sankey\" aria-labelledby=\"tab-sankey\" hidden=\"until-found\">"
    );
    let _ = writeln!(html, "      <div class=\"panel-inner\">");
    let _ = writeln!(
        html,
        "        <h2>Choice &rarr; Convergence &rarr; Reaction &rarr; Outcome Flow (Sankey)</h2>"
    );
    let _ = writeln!(html, "        <div class=\"meta-row\" style=\"margin-bottom:0.75rem\">");
    let _ = writeln!(html, "          <span class=\"badge pass\">Normal Flow</span>");
    let _ = writeln!(
        html,
        "          <span class=\"badge warn\">WILDCARD / FALLBACK</span>"
    );
    let _ = writeln!(html, "          <span class=\"badge info\">RARE &lt;1%</span>");
    let _ = writeln!(html, "          <span class=\"badge fail\">DEAD (0%)</span>");
    let _ = writeln!(html, "        </div>");
    let _ = writeln!(html, "        <figure class=\"diagram-card\">");
    let _ = writeln!(
        html,
        "          <div id=\"sankey-svg-host\" class=\"sankey-host\"><svg id=\"sankey-svg\" class=\"sankey-svg\" role=\"img\" aria-label=\"Sankey probability-mass flow diagram\"></svg></div>"
    );
    let _ = writeln!(
        html,
        "          <div class=\"inspector-bar\" id=\"sankey-inspector\" aria-live=\"polite\">Hover or focus any node or ribbon to inspect exact policy mass and MDP upper bound.</div>"
    );
    let _ = writeln!(
        html,
        "          <figcaption>Ribbon thickness reflects exact SIVI probability mass under policy <code>{}</code>. Thick amber ribbons indicate mass funneling into generic wildcard/default arms; dashed red links mark dead branches.</figcaption>",
        escape_html(&profile.policy)
    );
    let _ = writeln!(html, "        </figure>");

    // Consequence-Depth & Host-Effect Collapse Ribbon (Issue #28)
    if !profile.emit_collapse.is_empty() || !profile.consequence_depth.is_empty() {
        let _ = writeln!(
            html,
            "        <h3>Consequence-Depth &amp; Host-Effect Collapse Ribbon</h3>"
        );
        let _ = writeln!(
            html,
            "        <div class=\"card\" id=\"consequence-collapse-ribbon\">"
        );
        if !profile.emit_collapse.is_empty() {
            let _ = writeln!(html, "          <div class=\"pill-row\">");
            for ec in &profile.emit_collapse {
                let cls = if ec.flagged { "fail" } else { "pass" };
                let _ = writeln!(
                    html,
                    "            <span class=\"badge {cls}\">{}: {} arm(s) &rarr; {} emit(s) ({:.0}% collapse)</span>",
                    escape_html(&ec.table_name),
                    ec.reachable_arm_count,
                    ec.distinct_emit_signatures,
                    ec.emit_collapse_ratio * 100.0,
                );
            }
            let _ = writeln!(html, "          </div>");
        }
        if !profile.consequence_depth.is_empty() {
            let _ = writeln!(
                html,
                "          <ul class=\"muted\" style=\"margin:0.6rem 0 0 1.2rem;font-size:0.9rem;\">"
            );
            for cd in &profile.consequence_depth {
                let kind_lbl = match cd.kind {
                    jaquay_checker::ConsequenceKind::Mechanical => "MECHANICAL",
                    jaquay_checker::ConsequenceKind::TerminalProseOnly => "TERMINAL-PROSE",
                    jaquay_checker::ConsequenceKind::WriteOnly => "WRITE-ONLY",
                };
                let _ = writeln!(
                    html,
                    "            <li><strong>[{kind_lbl}]</strong> <code>{}</code>: {}</li>",
                    escape_html(&cd.var_name),
                    escape_html(&cd.detail),
                );
            }
            let _ = writeln!(html, "          </ul>");
        }
        let _ = writeln!(html, "        </div>");
    }

    let _ = writeln!(html, "        <h3>Flow Mass Table</h3>");
    let _ = writeln!(html, "        <div class=\"table-wrap\">");
    let _ = writeln!(html, "          <table>");
    let _ = writeln!(
        html,
        "            <caption>Accessible tabular breakdown of Sankey flow nodes</caption>"
    );
    let _ = writeln!(
        html,
        "            <thead><tr><th scope=\"col\">Stage</th><th scope=\"col\">Node</th><th scope=\"col\">Policy Mass</th><th scope=\"col\">MDP Max</th><th scope=\"col\">Status</th><th scope=\"col\">Detail</th></tr></thead>"
    );
    let _ = writeln!(html, "            <tbody>");
    for sn in &profile.sankey.nodes {
        let stage = profile
            .sankey
            .columns
            .get(sn.col)
            .map(|s| s.as_str())
            .unwrap_or("Stage");
        let badge = match sn.status.as_str() {
            "dead" => "<span class=\"badge fail\">DEAD</span>",
            "wildcard" => "<span class=\"badge warn\">WILDCARD</span>",
            "rare" => "<span class=\"badge info\">RARE &lt;1%</span>",
            _ => "<span class=\"badge pass\">NORMAL</span>",
        };
        let _ = writeln!(
            html,
            "              <tr><td>{}</td><td><code>{}</code></td><td>{:.2}%</td><td>{:.2}%</td><td>{badge}</td><td>{}</td></tr>",
            escape_html(stage),
            escape_html(&sn.label),
            sn.mass * 100.0,
            sn.mdp_max * 100.0,
            escape_html(&sn.detail)
        );
    }
    if profile.sankey.nodes.is_empty() {
        let _ = writeln!(
            html,
            "              <tr><td colspan=\"6\">No flow nodes available for this model.</td></tr>"
        );
    }
    let _ = writeln!(html, "            </tbody>");
    let _ = writeln!(html, "          </table>");
    let _ = writeln!(html, "        </div>");
    let _ = writeln!(html, "      </div>");
    let _ = writeln!(html, "    </div>");

}

fn render_panel_matrix(html: &mut String, profile: &NarrativeProfile) {
    // -----------------------------------------------------------------------
    // Panel 3: Clickable 2D/4D Reachable Matrix Grid
    // -----------------------------------------------------------------------
    let _ = writeln!(
        html,
        "    <div role=\"tabpanel\" id=\"panel-matrix\" aria-labelledby=\"tab-matrix\" hidden=\"until-found\">"
    );
    let _ = writeln!(html, "      <div class=\"panel-inner\">");
    let _ = writeln!(html, "        <div class=\"section-head\">");
    let _ = writeln!(
        html,
        "          <h2>Clickable Reachable Matrix Grid ({})</h2>",
        if profile.matrix.vars.is_empty() {
            "no scalar vars".to_string()
        } else {
            escape_html(&profile.matrix.vars.join(" × "))
        }
    );
    let _ = writeln!(html, "          <div class=\"matrix-toolbar\">");
    let _ = writeln!(
        html,
        "            <div class=\"segmented\" role=\"group\" aria-label=\"Filter matrix cells\">"
    );
    for (fid, flabel, pressed) in [
        ("all", "All", "true"),
        ("reachable", "Reachable", "false"),
        ("Specialized", "Specialized", "false"),
        ("Wildcard", "Wildcard", "false"),
        ("Unobserved", "Unobserved", "false"),
    ] {
        let _ = writeln!(
            html,
            "              <button type=\"button\" class=\"seg-btn\" data-mx-filter=\"{fid}\" aria-pressed=\"{pressed}\">{flabel}</button>"
        );
    }
    let _ = writeln!(html, "            </div>");
    if profile.matrix.vars.len() >= 2 && !profile.matrix.cartesian_capped {
        let _ = writeln!(
            html,
            "            <button type=\"button\" class=\"action-btn\" id=\"mx-swap-axes\">Swap Row/Col Axes</button>"
        );
    }
    let _ = writeln!(html, "          </div>");
    let _ = writeln!(html, "        </div>");

    let _ = writeln!(html, "        <div class=\"meta-row\" style=\"margin-bottom:0.75rem\">");
    let _ = writeln!(
        html,
        "          <span class=\"meta-chip\">Reachable: <strong>{}</strong> / {}</span>",
        profile.matrix.reachable_count, profile.matrix.cartesian_total
    );
    let _ = writeln!(
        html,
        "          <span class=\"badge pass\">Specialized: {}</span>",
        profile.matrix.specialized_count
    );
    let _ = writeln!(
        html,
        "          <span class=\"badge warn\">Wildcard: {}</span>",
        profile.matrix.wildcard_count
    );
    let _ = writeln!(
        html,
        "          <span class=\"badge info\">Unobserved: {}</span>",
        profile.matrix.unobserved_count
    );
    let _ = writeln!(html, "        </div>");
    if profile.matrix.cartesian_capped {
        let _ = writeln!(
            html,
            "        <p class=\"banner warn\" role=\"status\">Static Cartesian product ({}) exceeds 256 cells; displaying reachable combinations in compact grid/treemap mode. Pass <code>--vars v1,v2</code> to slice specific dimensions.</p>",
            profile.matrix.cartesian_total
        );
    }
    let _ = writeln!(
        html,
        "        <div id=\"matrix-grid-host\" class=\"matrix-host\"></div>"
    );
    let _ = writeln!(
        html,
        "        <p class=\"muted\">Click any reachable cell to open its kernel-replayed minimal witness playtrace and copyable <code>&lt;&lt;match&gt;&gt;</code> arm or <code>ambient</code> node snippet.</p>"
    );
    let _ = writeln!(html, "      </div>");
    let _ = writeln!(html, "    </div>");

}

fn render_panel_profiler(html: &mut String, profile: &NarrativeProfile) {
    // -----------------------------------------------------------------------
    // Panel 4: Tags & Blindspots Summary
    // -----------------------------------------------------------------------
    let _ = writeln!(
        html,
        "    <div role=\"tabpanel\" id=\"panel-profiler\" aria-labelledby=\"tab-profiler\" hidden=\"until-found\">"
    );
    let _ = writeln!(html, "      <div class=\"panel-inner\">");
    let _ = writeln!(
        html,
        "        <h2>Wildcard-Pressure &amp; Wasted Entropy Tables ({})</h2>",
        profile.wildcard_tables.len()
    );
    let _ = writeln!(html, "        <div class=\"table-wrap\">");
    let _ = writeln!(html, "          <table>");
    let _ = writeln!(
        html,
        "            <caption>Reaction tables ranked by wildcard absorption and wasted Shannon entropy H(S|A)</caption>"
    );
    let _ = writeln!(
        html,
        "            <thead><tr><th scope=\"col\">Table</th><th scope=\"col\">Hit Mass</th><th scope=\"col\">Reachable Tuples</th><th scope=\"col\">Specialized</th><th scope=\"col\">Wildcard Absorbed</th><th scope=\"col\">Wildcard Pressure</th><th scope=\"col\">Wasted H(S|A)</th></tr></thead>"
    );
    let _ = writeln!(html, "            <tbody>");
    for wt in &profile.wildcard_tables {
        let amb = if wt.ambient {
            " <span class=\"badge info\">ambient</span>"
        } else {
            ""
        };
        let _ = writeln!(
            html,
            "              <tr><td><code>{}</code>{amb}</td><td>{:.2}%</td><td>{}</td><td>{}</td><td>{}</td><td>{:.1}%</td><td>{:.2} bits</td></tr>",
            escape_html(&wt.table_name),
            wt.hit_mass * 100.0,
            wt.total_reachable_tuples,
            wt.specialized_tuple_count,
            wt.wildcard_absorbed_count,
            wt.wildcard_pressure_ratio * 100.0,
            wt.wasted_entropy_bits
        );
    }
    if profile.wildcard_tables.is_empty() {
        let _ = writeln!(
            html,
            "              <tr><td colspan=\"7\">No <code>&lt;&lt;match&gt;&gt;</code> reaction tables declared in this program.</td></tr>"
        );
    }
    let _ = writeln!(html, "            </tbody>");
    let _ = writeln!(html, "          </table>");
    let _ = writeln!(html, "        </div>");

    let _ = writeln!(
        html,
        "        <h2>Named State Tags ({})</h2>",
        profile.tags.len()
    );
    let _ = writeln!(html, "        <div class=\"table-wrap\">");
    let _ = writeln!(html, "          <table>");
    let _ = writeln!(
        html,
        "            <caption>Zero-state-cost named predicates (<code>tag</code>) with exact SIVI hitting probabilities and dialogue reactions</caption>"
    );
    let _ = writeln!(
        html,
        "            <thead><tr><th scope=\"col\">Tag</th><th scope=\"col\">Status</th><th scope=\"col\">Reachable States</th><th scope=\"col\">Policy Hit</th><th scope=\"col\">MDP [Min, Max]</th><th scope=\"col\">Reacting Nodes</th></tr></thead>"
    );
    let _ = writeln!(html, "            <tbody>");
    for tg in &profile.tags {
        let status = if tg.dead {
            "<span class=\"badge fail\">DEAD</span>"
        } else if tg.unreacted {
            "<span class=\"badge warn\">UNREACTED</span>"
        } else {
            "<span class=\"badge pass\">REACTED</span>"
        };
        let rnodes = if tg.reacting_nodes.is_empty() {
            "—".to_string()
        } else {
            escape_html(&tg.reacting_nodes.join(", "))
        };
        let _ = writeln!(
            html,
            "              <tr><td><code>{}</code></td><td>{status}</td><td>{}</td><td>{:.2}%</td><td>[{:.1}%, {:.1}%]</td><td>{rnodes}</td></tr>",
            escape_html(&tg.name),
            tg.reachable_states,
            tg.policy_mass * 100.0,
            tg.mdp_min * 100.0,
            tg.mdp_max * 100.0
        );
    }
    if profile.tags.is_empty() {
        let _ = writeln!(
            html,
            "              <tr><td colspan=\"6\">No named <code>tag</code> predicates declared in this program.</td></tr>"
        );
    }
    let _ = writeln!(html, "            </tbody>");
    let _ = writeln!(html, "          </table>");
    let _ = writeln!(html, "        </div>");
    let _ = writeln!(html, "      </div>");
    let _ = writeln!(html, "    </div>");

}

fn render_panel_dialogue(
    html: &mut String,
    prog: &CompiledProgram,
    report: &CheckReport,
    dead_nodes: &BTreeSet<&str>,
    dead_choices: &BTreeSet<&str>,
    dlg_edges: &[(u16, DialogueEdgeKind, u16)],
) {
    // -----------------------------------------------------------------------
    // Panel 5: Dialogue & Actions (existing panel preserved)
    // -----------------------------------------------------------------------
    let _ = writeln!(
        html,
        "    <div role=\"tabpanel\" id=\"panel-dialogue\" aria-labelledby=\"tab-dialogue\" hidden=\"until-found\">"
    );
    let _ = writeln!(html, "      <div class=\"panel-inner\">");
    let _ = writeln!(html, "        <h2>Dialogue Nodes ({})</h2>", prog.nodes.len());
    let _ = writeln!(html, "        <div class=\"table-wrap\">");
    let _ = writeln!(html, "          <table>");
    let _ = writeln!(
        html,
        "            <caption>Dialogue nodes, bindings, choices, and reachability</caption>"
    );
    let _ = writeln!(
        html,
        "            <thead><tr><th scope=\"col\">Node</th><th scope=\"col\">Location</th><th scope=\"col\">Reachability</th><th scope=\"col\">Choices &amp; Edges</th></tr></thead>"
    );
    let _ = writeln!(html, "            <tbody>");
    for node in &prog.nodes {
        let is_dead = dead_nodes.contains(node.title.as_str());
        let loc = node
            .location
            .map(|r| prog.regions[r as usize].as_str())
            .unwrap_or("—");
        let reach_badge = if is_dead {
            "<span class=\"badge warn\">UNREACHABLE</span>"
        } else {
            "<span class=\"badge pass\">REACHABLE</span>"
        };
        let mut details = Vec::new();
        for instr in &node.instrs {
            if let DialogueInstr::Choice { options } = instr {
                for opt in options {
                    let key = format!("{} -> {}", node.title, opt.label);
                    let dead_tag = if dead_choices.contains(key.as_str()) {
                        " [UNREACHABLE]"
                    } else {
                        ""
                    };
                    let once_tag = if opt.once_bit.is_some() { " [once]" } else { "" };
                    details.push(format!("choice: \"{}\"{once_tag}{dead_tag}", opt.label));
                }
            }
        }
        for (from, kind, to) in dlg_edges {
            if *from == node.id {
                let target_name = match kind {
                    DialogueEdgeKind::Jump | DialogueEdgeKind::Detour => {
                        prog.nodes[*to as usize].title.as_str()
                    }
                    DialogueEdgeKind::DoAction => prog.actions[*to as usize].name.as_str(),
                };
                details.push(format!("{}: {}", kind.label(), target_name));
            }
        }
        let details_html = if details.is_empty() {
            "—".to_string()
        } else {
            let mut ul = String::from("<ul class=\"compact-list\">");
            for d in details {
                let _ = write!(ul, "<li>{}</li>", escape_html(&d));
            }
            ul.push_str("</ul>");
            ul
        };
        let _ = writeln!(
            html,
            "              <tr><td><code>{}</code></td><td><code>{}</code></td><td>{reach_badge}</td><td>{details_html}</td></tr>",
            escape_html(&node.title),
            escape_html(loc)
        );
    }
    if prog.nodes.is_empty() {
        let _ = writeln!(
            html,
            "              <tr><td colspan=\"4\">No dialogue nodes declared.</td></tr>"
        );
    }
    let _ = writeln!(html, "            </tbody>");
    let _ = writeln!(html, "          </table>");
    let _ = writeln!(html, "        </div>");

    let _ = writeln!(
        html,
        "        <h2>World &amp; Host Actions ({})</h2>",
        prog.actions.len()
    );
    let _ = writeln!(html, "        <div class=\"table-wrap\">");
    let _ = writeln!(html, "          <table>");
    let _ = writeln!(
        html,
        "            <caption>World and host actions with contracts and reachability</caption>"
    );
    let _ = writeln!(
        html,
        "            <thead><tr><th scope=\"col\">Action</th><th scope=\"col\">Kind</th><th scope=\"col\">Requires</th><th scope=\"col\">Reachability</th></tr></thead>"
    );
    let _ = writeln!(html, "            <tbody>");
    for act in &prog.actions {
        let (dead_whole, dead_branches) =
            action_unreachable_status(&act.name, &report.unreachable_actions);
        let kind = if act.is_host { "host action" } else { "action" };
        let req = if act.requires.is_empty() {
            "true".to_string()
        } else {
            act.requires
                .iter()
                .map(|c| jaquay_ir::render_requires_clause(prog, c, &act.params))
                .collect::<Vec<_>>()
                .join("; ")
        };
        let reach = if dead_whole {
            "<span class=\"badge warn\">UNREACHABLE</span>".to_string()
        } else if !dead_branches.is_empty() {
            format!(
                "<span class=\"badge warn\">DEAD BRANCHES: {}</span>",
                escape_html(&dead_branches.join(", "))
            )
        } else {
            "<span class=\"badge pass\">REACHABLE</span>".to_string()
        };
        let _ = writeln!(
            html,
            "              <tr><td><code>{}</code></td><td>{kind}</td><td><code>{}</code></td><td>{reach}</td></tr>",
            escape_html(&act.name),
            escape_html(&req)
        );
    }
    if prog.actions.is_empty() {
        let _ = writeln!(
            html,
            "              <tr><td colspan=\"4\">No actions declared.</td></tr>"
        );
    }
    let _ = writeln!(html, "            </tbody>");
    let _ = writeln!(html, "          </table>");
    let _ = writeln!(html, "        </div>");
    let _ = writeln!(html, "      </div>");
    let _ = writeln!(html, "    </div>");

}

fn render_panel_verify(
    html: &mut String,
    report: &CheckReport,
    failing_props: &[&PropertyReport],
    initial_cx_name: Option<&str>,
    start_on_cx: bool,
) {
    // -----------------------------------------------------------------------
    // Panel 6: Verification & Counterexamples (existing panel preserved)
    // -----------------------------------------------------------------------
    let p6_hidden = if start_on_cx {
        ""
    } else {
        " hidden=\"until-found\""
    };
    let _ = writeln!(
        html,
        "    <div role=\"tabpanel\" id=\"panel-verify\" aria-labelledby=\"tab-verify\"{p6_hidden}>"
    );
    let _ = writeln!(html, "      <div class=\"panel-inner\">");
    let _ = writeln!(html, "        <h2>Verification Properties</h2>");
    let _ = writeln!(html, "        <div class=\"table-wrap\">");
    let _ = writeln!(html, "          <table>");
    let _ = writeln!(
        html,
        "            <caption>Model-checked properties and runtime contract checks</caption>"
    );
    let _ = writeln!(
        html,
        "            <thead><tr><th scope=\"col\">Property</th><th scope=\"col\">Kind</th><th scope=\"col\">Verdict</th><th scope=\"col\">Kernel Replay</th><th scope=\"col\">Detail</th></tr></thead>"
    );
    let _ = writeln!(html, "            <tbody>");
    for prop in report.runtime_errors.iter().chain(report.properties.iter()) {
        let v_html = match prop.verdict {
            Verdict::Pass => "<span class=\"badge pass\">PASS</span>",
            Verdict::Fail => "<span class=\"badge fail\">FAIL</span>",
            Verdict::BoundedUnknown => "<span class=\"badge warn\">BOUNDED / UNKNOWN</span>",
            Verdict::UnsupportedInSlice => "<span class=\"badge warn\">UNSUPPORTED / SLICE</span>",
            Verdict::UnsupportedInSymbolic => {
                "<span class=\"badge warn\">UNSUPPORTED / SYMBOLIC</span>"
            }
        };
        let replay = if prop.trace.is_empty() && prop.cycle.is_empty() {
            "—"
        } else if prop.trace_replayed {
            "Verified"
        } else {
            "Not replayed"
        };
        let _ = writeln!(
            html,
            "              <tr><td><code>{}</code></td><td>{}</td><td>{v_html}</td><td>{replay}</td><td>{}</td></tr>",
            escape_html(&prop.name),
            escape_html(&prop.kind),
            escape_html(&prop.detail)
        );
    }
    let _ = writeln!(html, "            </tbody>");
    let _ = writeln!(html, "          </table>");
    let _ = writeln!(html, "        </div>");

    let _ = writeln!(html, "        <h2>Counterexample Scrubber</h2>");
    if failing_props.is_empty() {
        let _ = writeln!(
            html,
            "        <p class=\"muted\">No failing properties in this verification run — no counterexample trace to scrub.</p>"
        );
    } else {
        let _ = writeln!(html, "        <div class=\"scrubber-card\" id=\"cx-scrubber\">");
        let _ = writeln!(html, "          <div class=\"scrubber-controls\">");
        let _ = writeln!(
            html,
            "            <label for=\"cx-select\">Failing property:</label>"
        );
        let _ = writeln!(html, "            <select id=\"cx-select\">");
        for p in failing_props {
            let sel = if initial_cx_name == Some(p.name.as_str()) {
                " selected"
            } else {
                ""
            };
            let _ = writeln!(
                html,
                "              <option value=\"{}\"{sel}>{} ({})</option>",
                escape_html(&p.name),
                escape_html(&p.name),
                escape_html(&p.kind)
            );
        }
        let _ = writeln!(html, "            </select>");
        let _ = writeln!(html, "            <button type=\"button\" id=\"cx-first\">First</button>");
        let _ = writeln!(html, "            <button type=\"button\" id=\"cx-prev\">Prev</button>");
        let _ = writeln!(html, "            <button type=\"button\" id=\"cx-next\">Next</button>");
        let _ = writeln!(html, "            <button type=\"button\" id=\"cx-last\">Last</button>");
        let _ = writeln!(html, "          </div>");
        let _ = writeln!(html, "          <div class=\"scrubber-slider\">");
        let _ = writeln!(html, "            <label for=\"cx-range\">Trace step:</label>");
        let _ = writeln!(
            html,
            "            <input id=\"cx-range\" type=\"range\" min=\"0\" max=\"0\" value=\"0\">"
        );
        let _ = writeln!(
            html,
            "            <span id=\"cx-status\" aria-live=\"polite\"></span>"
        );
        let _ = writeln!(html, "          </div>");
        let _ = writeln!(html, "          <p id=\"cx-detail\" class=\"muted\"></p>");
        let _ = writeln!(html, "          <div class=\"cx-grid\">");
        let _ = writeln!(html, "            <div>");
        let _ = writeln!(html, "              <h3>Trace Steps</h3>");
        let _ = writeln!(html, "              <ol id=\"cx-steps\" class=\"trace-list\"></ol>");
        let _ = writeln!(html, "            </div>");
        let _ = writeln!(html, "            <div>");
        let _ = writeln!(html, "              <h3>State &amp; Diff</h3>");
        let _ = writeln!(html, "              <div class=\"table-wrap\">");
        let _ = writeln!(html, "                <table>");
        let _ = writeln!(
            html,
            "                  <caption>World state at selected step with changes from previous step</caption>"
        );
        let _ = writeln!(
            html,
            "                  <thead><tr><th scope=\"col\">Variable</th><th scope=\"col\">Value</th><th scope=\"col\">Diff</th></tr></thead>"
        );
        let _ = writeln!(html, "                  <tbody id=\"cx-diff-body\"></tbody>");
        let _ = writeln!(html, "                </table>");
        let _ = writeln!(html, "              </div>");
        let _ = writeln!(html, "            </div>");
        let _ = writeln!(html, "          </div>");
        let _ = writeln!(html, "        </div>");
    }
    let _ = writeln!(html, "      </div>");
    let _ = writeln!(html, "    </div>");

}

fn render_panel_exports(html: &mut String, mermaid_src: &str, dot_src: &str) {
    // -----------------------------------------------------------------------
    // Panel 7: Mermaid / DOT Source Exports (using modern command="--copy")
    // -----------------------------------------------------------------------
    let _ = writeln!(
        html,
        "    <div role=\"tabpanel\" id=\"panel-exports\" aria-labelledby=\"tab-exports\" hidden=\"until-found\">"
    );
    let _ = writeln!(html, "      <div class=\"panel-inner\">");
    let _ = writeln!(html, "        <h2>Mermaid Source</h2>");
    let _ = writeln!(html, "        <span class=\"copy-wrap\">");
    let _ = writeln!(
        html,
        "          <button type=\"button\" class=\"copy-btn\" command=\"--copy\" commandfor=\"mermaid-src\">Copy Mermaid</button>"
    );
    let _ = writeln!(html, "          <span class=\"copy-tip\" role=\"status\"></span>");
    let _ = writeln!(html, "        </span>");
    let _ = writeln!(
        html,
        "        <pre id=\"mermaid-src\"><code>{}</code></pre>",
        escape_html(mermaid_src)
    );
    let _ = writeln!(html, "        <h2>Graphviz DOT Source</h2>");
    let _ = writeln!(html, "        <span class=\"copy-wrap\">");
    let _ = writeln!(
        html,
        "          <button type=\"button\" class=\"copy-btn\" command=\"--copy\" commandfor=\"dot-src\">Copy DOT</button>"
    );
    let _ = writeln!(html, "          <span class=\"copy-tip\" role=\"status\"></span>");
    let _ = writeln!(html, "        </span>");
    let _ = writeln!(
        html,
        "        <pre id=\"dot-src\"><code>{}</code></pre>",
        escape_html(dot_src)
    );
    let _ = writeln!(html, "      </div>");
    let _ = writeln!(html, "    </div>");

}
