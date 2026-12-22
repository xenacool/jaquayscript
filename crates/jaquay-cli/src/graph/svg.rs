//! Standalone SVG topology renderer (layered Sugiyama-style layout + collision-avoiding edge pills).

use super::escape_html;
use jaquay_checker::{CheckReport, PropertyReport};
use jaquay_codegen::render_expr;
use jaquay_ir::{CompiledProgram, current_region};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::f64::consts::TAU;
use std::fmt::Write as _;

pub(super) fn render_navmap_svg(prog: &CompiledProgram) -> String {
    let n = prog.regions.len();
    if n == 0 {
        return "<p>No regions declared in this program.</p>".to_string();
    }
    let init = prog.initial_state();
    let init_region = current_region(prog, &init);

    let width = 760.0_f64;
    let height = 360.0_f64;
    let cx = width / 2.0;
    let cy = height / 2.0;
    let rx = if n <= 2 { 190.0 } else { 255.0 };
    let ry = if n <= 2 { 60.0 } else { 120.0 };

    let mut coords: Vec<(f64, f64)> = Vec::with_capacity(n);
    for i in 0..n {
        let angle = -std::f64::consts::FRAC_PI_2 + TAU * (i as f64) / (n as f64);
        let x = if n == 1 { cx } else { cx + rx * angle.cos() };
        let y = if n == 1 { cy } else { cy + ry * angle.sin() };
        coords.push((x, y));
    }

    // Track bidirectional edge pairs so we offset opposite arrows cleanly.
    let edge_set: BTreeSet<(u16, u16)> = prog.nav_edges.iter().map(|e| (e.from, e.to)).collect();

    let mut svg = String::new();
    let _ = writeln!(
        svg,
        "<svg class=\"nav-svg\" role=\"img\" viewBox=\"0 0 760 360\" aria-labelledby=\"nav-svg-title\">"
    );
    let _ = writeln!(
        svg,
        "  <title id=\"nav-svg-title\">NavMap topology graph with {} regions and {} directed edges</title>",
        prog.regions.len(),
        prog.nav_edges.len()
    );
    let _ = writeln!(svg, "  <defs>");
    let _ = writeln!(
        svg,
        "    <marker id=\"arrow-open\" viewBox=\"0 0 10 10\" refX=\"9\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\">"
    );
    let _ = writeln!(svg, "      <path d=\"M 0 1 L 10 5 L 0 9 z\" fill=\"currentColor\"/>");
    let _ = writeln!(svg, "    </marker>");
    let _ = writeln!(svg, "  </defs>");

    // Edges
    for edge in &prog.nav_edges {
        let (x1, y1) = coords[edge.from as usize];
        let (x2, y2) = coords[edge.to as usize];
        let dx = x2 - x1;
        let dy = y2 - y1;
        let len = (dx * dx + dy * dy).sqrt().max(1.0);
        let ux = dx / len;
        let uy = dy / len;
        let pad = 42.0;
        let sx = x1 + ux * pad;
        let sy = y1 + uy * pad;
        let ex = x2 - ux * pad;
        let ey = y2 - uy * pad;

        let guard = render_expr(prog, &edge.guard);
        let guarded = guard != "true";
        let bidi = edge_set.contains(&(edge.to, edge.from));
        let curve = if bidi { 22.0 } else { 0.0 };
        let mx = (sx + ex) / 2.0 - uy * curve;
        let my = (sy + ey) / 2.0 + ux * curve;
        let dash = if guarded { " stroke-dasharray=\"5 4\"" } else { "" };
        let cls = if guarded { "nav-edge guarded" } else { "nav-edge" };

        let _ = writeln!(
            svg,
            "  <path class=\"{cls}\" d=\"M {sx:.1} {sy:.1} Q {mx:.1} {my:.1} {ex:.1} {ey:.1}\" fill=\"none\"{dash} marker-end=\"url(#arrow-open)\"/>"
        );
    }

    // Region nodes
    for (idx, region) in prog.regions.iter().enumerate() {
        let (x, y) = coords[idx];
        let is_start = init_region == Some(idx as u16);
        let cls = if is_start { "nav-node start" } else { "nav-node" };
        let _ = writeln!(svg, "  <g class=\"{cls}\" data-region=\"{}\">", escape_html(region));
        let _ = writeln!(
            svg,
            "    <rect x=\"{:.1}\" y=\"{:.1}\" width=\"116\" height=\"36\" rx=\"8\"/>",
            x - 58.0,
            y - 18.0
        );
        let _ = writeln!(
            svg,
            "    <text x=\"{x:.1}\" y=\"{:.1}\" text-anchor=\"middle\">{}</text>",
            y + 4.0,
            escape_html(region)
        );
        if is_start {
            let _ = writeln!(
                svg,
                "    <text class=\"nav-badge\" x=\"{x:.1}\" y=\"{:.1}\" text-anchor=\"middle\">START</text>",
                y - 24.0
            );
        }
        let _ = writeln!(svg, "  </g>");
    }

    let _ = writeln!(svg, "</svg>");
    svg
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuardCategory {
    Open,
    Skill,
    SealOrBoss,
    Dynamic,
}

fn classify_guard(guard: &str) -> GuardCategory {
    if guard == "true" {
        return GuardCategory::Open;
    }
    let lower = guard.to_ascii_lowercase();
    if lower.contains("breached")
        || lower.contains("warden")
        || lower.contains("silenced")
        || lower.contains("seal")
        || lower.contains("boss")
        || lower.contains("remaining")
    {
        GuardCategory::SealOrBoss
    } else if lower.contains("skill")
        || lower.contains("paraglider")
        || lower.contains("tether")
        || lower.contains("fuse")
        || lower.contains("ascend")
        || lower.contains("has_")
    {
        GuardCategory::Skill
    } else {
        GuardCategory::Dynamic
    }
}

fn truncate_label(s: &str, max_chars: usize) -> String {
    let count = s.chars().count();
    if count <= max_chars {
        return s.to_string();
    }
    let mut out: String = s.chars().take(max_chars.saturating_sub(1)).collect();
    out.push('…');
    out
}

/// Standalone Mermaid-style layered NavMap SVG with conditional edge guard pills,
/// region dialogue badges, failure-trace highlighting, and verification summary banner.
pub fn render_svg(
    prog: &CompiledProgram,
    path: &str,
    report: &CheckReport,
    highlighted: Option<&PropertyReport>,
) -> String {
    let n = prog.regions.len();
    let init = prog.initial_state();
    let init_region = current_region(prog, &init);
    let dead_nodes: BTreeSet<&str> = report.unreachable_nodes.iter().map(|s| s.as_str()).collect();

    // Collect failure-highlighted Move(A->B) edges if `--highlight-failure` was requested.
    let mut cx_moves: BTreeSet<(String, String)> = BTreeSet::new();
    if let Some(prop) = highlighted {
        for step in prop.trace.iter().chain(prop.cycle.iter()) {
            if let Some(inner) = step
                .action
                .strip_prefix("Move(")
                .and_then(|s| s.strip_suffix(')'))
                && let Some((a, b)) = inner.split_once("->")
            {
                cx_moves.insert((a.to_string(), b.to_string()));
            }
        }
    }

    // Attach dialogue nodes to their declared regions.
    let mut region_dialogues: Vec<Vec<(String, bool)>> = vec![Vec::new(); n];
    for node in &prog.nodes {
        if let Some(loc) = node.location
            && (loc as usize) < n
        {
            let dead = dead_nodes.contains(node.title.as_str());
            region_dialogues[loc as usize].push((node.title.clone(), dead));
        }
    }

    // Progression-weighted shortest-path column ranking (unconditional edge = cost 1,
    // conditional/gated edge = cost 2), compressed to dense columns so Act 0 -> Act 1 ->
    // 50% Seal -> Act 2 -> Finale flows cleanly left-to-right without cramming into 1 column.
    let mut ranks: Vec<Option<usize>> = vec![None; n];
    if n > 0 {
        let mut adj: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
        for e in &prog.nav_edges {
            let u = e.from as usize;
            let v = e.to as usize;
            if u < n && v < n && u != v {
                let w = if render_expr(prog, &e.guard) == "true" { 1 } else { 2 };
                adj[u].push((v, w));
            }
        }
        let start = init_region.map(|r| r as usize).unwrap_or(0).min(n - 1);
        let mut dist: Vec<usize> = vec![usize::MAX; n];
        dist[start] = 0;
        let mut q = VecDeque::new();
        q.push_back(start);
        while let Some(u) = q.pop_front() {
            let du = dist[u];
            for &(v, w) in &adj[u] {
                if du.saturating_add(w) < dist[v] {
                    dist[v] = du + w;
                    q.push_back(v);
                }
            }
        }
        let distinct: Vec<usize> = dist
            .iter()
            .copied()
            .filter(|&d| d != usize::MAX)
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect();
        let compress: BTreeMap<usize, usize> = distinct
            .iter()
            .enumerate()
            .map(|(col, &d)| (d, col))
            .collect();
        let fallback_col = distinct.len();
        for i in 0..n {
            ranks[i] = Some(compress.get(&dist[i]).copied().unwrap_or(fallback_col));
        }
    }

    let mut columns: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (idx, r) in ranks.iter().enumerate() {
        columns.entry(r.unwrap_or(0)).or_default().push(idx);
    }

    let num_cols = columns.len().max(1);
    let max_rows = columns.values().map(|c| c.len()).max().unwrap_or(1);

    let card_w = 186.0_f64;
    let card_base_h = 52.0_f64;
    let col_step = 365.0_f64;
    let row_step = 138.0_f64;
    let margin_x = 92.0_f64;
    let header_h = 84.0_f64;
    let footer_h = 68.0_f64;
    let top_pad = header_h + 52.0;

    let canvas_w = (margin_x * 2.0 + (num_cols.saturating_sub(1) as f64) * col_step + card_w)
        .max(980.0);
    let body_h = ((max_rows as f64) * row_step).max(280.0);
    let canvas_h = top_pad + body_h + footer_h + 28.0;

    // Deterministic node center coordinates, row positions & card heights.
    let mut coords: Vec<(f64, f64)> = vec![(canvas_w / 2.0, top_pad + body_h / 2.0); n];
    let mut row_in_col: Vec<usize> = vec![0; n];
    let mut card_heights: Vec<f64> = vec![card_base_h; n];
    for (idx, dlgs) in region_dialogues.iter().enumerate() {
        if !dlgs.is_empty() {
            let shown = dlgs.len().min(3);
            card_heights[idx] = card_base_h + (shown as f64) * 16.0 + 4.0;
        }
    }
    for (col_idx, (_rank, nodes_in_col)) in columns.iter().enumerate() {
        let x = margin_x + card_w / 2.0 + (col_idx as f64) * col_step;
        let col_h = (nodes_in_col.len().saturating_sub(1) as f64) * row_step;
        let y_start = top_pad + (body_h - col_h) / 2.0;
        for (row_idx, &nid) in nodes_in_col.iter().enumerate() {
            coords[nid] = (x, y_start + (row_idx as f64) * row_step);
            row_in_col[nid] = row_idx;
        }
    }

    // Collapse symmetric bidirectional edges with identical guards into clean <-> arcs.
    #[derive(Clone)]
    struct SvgEdge {
        from: usize,
        to: usize,
        guard: String,
        bidirectional: bool,
        highlighted: bool,
    }
    let mut edge_guards: BTreeMap<(usize, usize), Vec<String>> = BTreeMap::new();
    for e in &prog.nav_edges {
        let u = e.from as usize;
        let v = e.to as usize;
        if u < n && v < n {
            let g = render_expr(prog, &e.guard);
            let list = edge_guards.entry((u, v)).or_default();
            if !list.contains(&g) {
                list.push(g);
            }
        }
    }
    let mut merged_edges: Vec<SvgEdge> = Vec::new();
    let mut consumed: BTreeSet<(usize, usize)> = BTreeSet::new();
    for (&(u, v), guards) in &edge_guards {
        if consumed.contains(&(u, v)) {
            continue;
        }
        let guard_str = guards.join(" || ");
        let rev_same = u != v
            && edge_guards
                .get(&(v, u))
                .is_some_and(|rg| rg.join(" || ") == guard_str);
        if rev_same {
            consumed.insert((v, u));
        }
        consumed.insert((u, v));
        let u_name = &prog.regions[u];
        let v_name = &prog.regions[v];
        let is_hl = cx_moves.contains(&(u_name.clone(), v_name.clone()))
            || (rev_same && cx_moves.contains(&(v_name.clone(), u_name.clone())));
        merged_edges.push(SvgEdge {
            from: u,
            to: v,
            guard: guard_str,
            bidirectional: rev_same,
            highlighted: is_hl,
        });
    }

    let guarded_count = merged_edges.iter().filter(|e| e.guard != "true").count();
    let verdict_label = if report.truncated {
        "TRUNCATED"
    } else if report.overall_pass {
        "VERIFIED PASS"
    } else {
        "FAIL"
    };
    let verdict_bg = if report.truncated {
        "#b45309"
    } else if report.overall_pass {
        "#047857"
    } else {
        "#b91c1c"
    };

    let mut svg = String::with_capacity(16_384);
    let _ = writeln!(svg, "<?xml version=\"1.0\" encoding=\"UTF-8\"?>");
    let _ = writeln!(
        svg,
        "<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 {canvas_w:.0} {canvas_h:.0}\" width=\"{canvas_w:.0}\" height=\"{canvas_h:.0}\" role=\"img\" aria-labelledby=\"jaq-svg-title\">"
    );
    let _ = writeln!(
        svg,
        "  <title id=\"jaq-svg-title\">JaquayScript NavMap: {} ({} regions, {} edges)</title>",
        escape_html(path),
        n,
        merged_edges.len()
    );
    let _ = writeln!(svg, "  <defs>");
    let _ = writeln!(
        svg,
        "    <filter id=\"card-shadow\" x=\"-8%\" y=\"-8%\" width=\"116%\" height=\"124%\"><feDropShadow dx=\"0\" dy=\"3\" stdDeviation=\"4\" flood-color=\"#020617\" flood-opacity=\"0.38\"/></filter>"
    );
    for (id, color) in [
        ("arrow-open", "#64748b"),
        ("arrow-skill", "#f59e0b"),
        ("arrow-seal", "#f43f5e"),
        ("arrow-dyn", "#a78bfa"),
        ("arrow-hl", "#ef4444"),
    ] {
        let _ = writeln!(
            svg,
            "    <marker id=\"{id}\" viewBox=\"0 0 10 10\" refX=\"9\" refY=\"5\" markerWidth=\"7\" markerHeight=\"7\" orient=\"auto-start-reverse\"><path d=\"M 0 1 L 10 5 L 0 9 z\" fill=\"{color}\"/></marker>"
        );
    }
    let _ = writeln!(svg, "  </defs>");
    let _ = writeln!(
        svg,
        "  <style>
    .bg {{ fill: #0b1120; }}
    .hdr {{ fill: #111827; stroke: #1e293b; stroke-width: 1.5; }}
    .title {{ fill: #f8fafc; font: 700 18px ui-sans-serif, -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif; }}
    .sub {{ fill: #94a3b8; font: 500 12px ui-monospace, SFMono-Regular, Menlo, monospace; }}
    .badge-txt {{ fill: #ffffff; font: 700 11px ui-monospace, SFMono-Regular, Menlo, monospace; }}
    .node-card {{ fill: #151f33; stroke: #334155; stroke-width: 1.6; filter: url(#card-shadow); }}
    .node-card.start {{ stroke: #14b8a6; stroke-width: 2.4; }}
    .node-card.has-dlg {{ stroke: #6366f1; stroke-width: 1.8; }}
    .node-title {{ fill: #f1f5f9; font: 700 13px ui-sans-serif, -apple-system, sans-serif; }}
    .node-sub {{ fill: #cbd5e1; font: 500 10.5px ui-monospace, SFMono-Regular, Menlo, monospace; }}
    .node-sub.dead {{ fill: #fda4af; font-weight: 700; }}
    .guard-pill {{ fill: #0f172a; stroke-width: 1.2; }}
    .guard-txt {{ font: 600 10px ui-monospace, SFMono-Regular, Menlo, monospace; }}
    .legend-txt {{ fill: #cbd5e1; font: 500 11.5px ui-sans-serif, -apple-system, sans-serif; }}
  </style>"
    );

    // Canvas background & header
    let _ = writeln!(
        svg,
        "  <rect class=\"bg\" x=\"0\" y=\"0\" width=\"{canvas_w:.0}\" height=\"{canvas_h:.0}\"/>"
    );
    let _ = writeln!(
        svg,
        "  <rect class=\"hdr\" x=\"18\" y=\"14\" width=\"{:.0}\" height=\"62\" rx=\"10\"/>",
        canvas_w - 36.0
    );
    let _ = writeln!(
        svg,
        "  <text class=\"title\" x=\"36\" y=\"40\">JaquayScript NavMap — {}</text>",
        escape_html(path)
    );
    let _ = writeln!(
        svg,
        "  <text class=\"sub\" x=\"36\" y=\"60\">Regions: {} | Edges: {} ({} conditional) | States: {} ({} transitions) | Layers: {}</text>",
        n,
        merged_edges.len(),
        guarded_count,
        report.states_explored,
        report.transitions_explored,
        num_cols
    );
    let _ = writeln!(
        svg,
        "  <rect x=\"{:.0}\" y=\"29\" width=\"136\" height=\"28\" rx=\"14\" fill=\"{verdict_bg}\"/>",
        canvas_w - 172.0
    );
    let _ = writeln!(
        svg,
        "  <text class=\"badge-txt\" x=\"{:.0}\" y=\"47\" text-anchor=\"middle\">{verdict_label}</text>",
        canvas_w - 104.0
    );

    // Subtle column layer guides
    for col_idx in 0..num_cols {
        let x = margin_x + card_w / 2.0 + (col_idx as f64) * col_step;
        let _ = writeln!(
            svg,
            "  <line x1=\"{x:.1}\" y1=\"{:.1}\" x2=\"{x:.1}\" y2=\"{:.1}\" stroke=\"#1e293b\" stroke-width=\"1\" stroke-dasharray=\"3 6\"/>",
            top_pad - 24.0,
            top_pad + body_h + 6.0
        );
        let _ = writeln!(
            svg,
            "  <text class=\"sub\" x=\"{x:.1}\" y=\"{:.1}\" text-anchor=\"middle\" opacity=\"0.65\">Tier {col_idx}</text>",
            top_pad - 30.0
        );
    }

    // Pass 1: Edge paths (drawn beneath cards)
    let mut pill_draws: Vec<(f64, f64, String, &'static str)> = Vec::new();
    for (edge_idx, e) in merged_edges.iter().enumerate() {
        let (x1, y1) = coords[e.from];
        let (x2, y2) = coords[e.to];
        let cat = classify_guard(&e.guard);
        let (stroke, marker_id, dash) = if e.highlighted {
            ("#ef4444", "arrow-hl", "")
        } else {
            match cat {
                GuardCategory::Open => ("#64748b", "arrow-open", ""),
                GuardCategory::Skill => ("#f59e0b", "arrow-skill", " stroke-dasharray=\"7 4\""),
                GuardCategory::SealOrBoss => ("#f43f5e", "arrow-seal", " stroke-dasharray=\"6 3\""),
                GuardCategory::Dynamic => ("#a78bfa", "arrow-dyn", " stroke-dasharray=\"5 4\""),
            }
        };
        let stroke_w = if e.highlighted {
            "3.2"
        } else if cat == GuardCategory::Open {
            "1.7"
        } else {
            "2.2"
        };

        let r1 = ranks[e.from].unwrap_or(0);
        let r2 = ranks[e.to].unwrap_or(0);
        let col_span = r1.abs_diff(r2);
        let half_w = card_w / 2.0 + 5.0;
        let half_h1 = card_heights[e.from] / 2.0 + 5.0;
        let half_h2 = card_heights[e.to] / 2.0 + 5.0;

        let (sx, sy, cx_pt, cy_pt, ex, ey) = if col_span == 0 {
            // Same-column connection: route smoothly out the side of the column so it never cuts across cards!
            let row_gap = row_in_col[e.from].abs_diff(row_in_col[e.to]).max(1);
            let side = if edge_idx % 2 == 0 { 1.0 } else { -1.0 };
            if row_gap == 1 {
                let sign_y = if y2 >= y1 { 1.0 } else { -1.0 };
                let s_y = y1 + sign_y * half_h1;
                let e_y = y2 - sign_y * half_h2;
                let bow_x = 26.0 * side;
                (x1, s_y, x1 + bow_x, (s_y + e_y) / 2.0, x2, e_y)
            } else {
                let s_x = x1 + side * half_w;
                let e_x = x2 + side * half_w;
                let out_x = side * (58.0 + (row_gap as f64) * 28.0);
                (s_x, y1, s_x + out_x, (y1 + y2) / 2.0, e_x, y2)
            }
        } else {
            // Cross-column connection: exit right/left faces cleanly toward target column.
            let dir_x = if x2 >= x1 { 1.0 } else { -1.0 };
            let s_x = x1 + dir_x * half_w;
            let e_x = x2 - dir_x * half_w;
            let s_y = y1;
            let e_y = y2;
            let sign = if edge_idx % 2 == 0 { 1.0 } else { -1.0 };
            let bow_y = if col_span > 1 {
                (56.0 + (col_span as f64 - 1.0) * 28.0) * sign
            } else if !e.bidirectional {
                18.0 * sign
            } else {
                0.0
            };
            (s_x, s_y, (s_x + e_x) / 2.0, (s_y + e_y) / 2.0 + bow_y, e_x, e_y)
        };

        // Exact quadratic Bezier midpoint at t=0.5
        let mx = 0.25 * sx + 0.5 * cx_pt + 0.25 * ex;
        let my = 0.25 * sy + 0.5 * cy_pt + 0.25 * ey;

        let start_marker = if e.bidirectional {
            format!(" marker-start=\"url(#{marker_id})\"")
        } else {
            String::new()
        };
        let _ = writeln!(
            svg,
            "  <path d=\"M {sx:.1} {sy:.1} Q {cx_pt:.1} {cy_pt:.1} {ex:.1} {ey:.1}\" fill=\"none\" stroke=\"{stroke}\" stroke-width=\"{stroke_w}\"{dash}{start_marker} marker-end=\"url(#{marker_id})\" opacity=\"0.90\"/>"
        );

        if e.guard != "true" {
            pill_draws.push((mx, my, e.guard.clone(), stroke));
        }
    }

    // Pass 2: Region cards
    let mut occupied_boxes: Vec<(f64, f64, f64, f64)> = Vec::with_capacity(n + pill_draws.len());
    for (idx, region) in prog.regions.iter().enumerate() {
        let (x, y) = coords[idx];
        let h = card_heights[idx];
        let rx0 = x - card_w / 2.0;
        let ry0 = y - h / 2.0;
        occupied_boxes.push((rx0 - 4.0, ry0 - 6.0, rx0 + card_w + 4.0, ry0 + h + 4.0));
        let is_start = init_region == Some(idx as u16);
        let has_dlg = !region_dialogues[idx].is_empty();
        let card_cls = if is_start {
            "node-card start"
        } else if has_dlg {
            "node-card has-dlg"
        } else {
            "node-card"
        };
        let accent = if is_start {
            "#14b8a6"
        } else if has_dlg {
            "#6366f1"
        } else {
            "#38bdf8"
        };
        let _ = writeln!(svg, "  <g data-region=\"{}\">", escape_html(region));
        let _ = writeln!(
            svg,
            "    <rect class=\"{card_cls}\" x=\"{rx0:.1}\" y=\"{ry0:.1}\" width=\"{card_w:.1}\" height=\"{h:.1}\" rx=\"10\"/>"
        );
        let _ = writeln!(
            svg,
            "    <rect x=\"{rx0:.1}\" y=\"{ry0:.1}\" width=\"{card_w:.1}\" height=\"5\" rx=\"2.5\" fill=\"{accent}\"/>"
        );
        let _ = writeln!(
            svg,
            "    <text class=\"node-title\" x=\"{x:.1}\" y=\"{:.1}\" text-anchor=\"middle\">{}</text>",
            ry0 + 27.0,
            escape_html(&truncate_label(region, 24))
        );
        if is_start {
            let _ = writeln!(
                svg,
                "    <rect x=\"{:.1}\" y=\"{:.1}\" width=\"52\" height=\"16\" rx=\"8\" fill=\"#0f766e\"/>",
                x - 26.0,
                ry0 - 11.0
            );
            let _ = writeln!(
                svg,
                "    <text class=\"badge-txt\" x=\"{x:.1}\" y=\"{:.1}\" text-anchor=\"middle\">START</text>",
                ry0 + 0.5
            );
        }
        for (d_idx, (title, dead)) in region_dialogues[idx].iter().take(3).enumerate() {
            let dy_txt = ry0 + 45.0 + (d_idx as f64) * 15.5;
            let cls = if *dead { "node-sub dead" } else { "node-sub" };
            let prefix = if *dead { "! " } else { "› " };
            let _ = writeln!(
                svg,
                "    <text class=\"{cls}\" x=\"{x:.1}\" y=\"{dy_txt:.1}\" text-anchor=\"middle\">{}{}</text>",
                prefix,
                escape_html(&truncate_label(title, 22))
            );
        }
        let _ = writeln!(svg, "  </g>");
    }

    // Pass 3: Conditional edge guard pills with greedy collision avoidance against cards & other pills.
    let overlaps_any = |x0: f64, y0: f64, x1: f64, y1: f64, boxes: &[(f64, f64, f64, f64)]| -> bool {
        boxes
            .iter()
            .any(|&(bx0, by0, bx1, by1)| x0 < bx1 && x1 > bx0 && y0 < by1 && y1 > by0)
    };
    for (px_init, py_init, full_guard, stroke) in pill_draws {
        let label = truncate_label(&full_guard, 40);
        let pill_w = ((label.chars().count() as f64) * 6.2 + 16.0).clamp(56.0, 276.0);
        let pill_h = 18.0;
        let mut px = px_init.clamp(24.0 + pill_w / 2.0, canvas_w - 24.0 - pill_w / 2.0);
        let mut py = py_init.clamp(header_h + 24.0, canvas_h - footer_h - 14.0);
        let candidates: [(f64, f64); 11] = [
            (0.0, 0.0),
            (0.0, -22.0),
            (0.0, 22.0),
            (0.0, -44.0),
            (0.0, 44.0),
            (48.0, -22.0),
            (-48.0, -22.0),
            (48.0, 22.0),
            (-48.0, 22.0),
            (0.0, -66.0),
            (0.0, 66.0),
        ];
        for (dx, dy) in candidates {
            let cx = (px + dx).clamp(24.0 + pill_w / 2.0, canvas_w - 24.0 - pill_w / 2.0);
            let cy = (py + dy).clamp(header_h + 24.0, canvas_h - footer_h - 14.0);
            let x0 = cx - pill_w / 2.0 - 2.0;
            let y0 = cy - pill_h / 2.0 - 2.0;
            let x1 = cx + pill_w / 2.0 + 2.0;
            let y1 = cy + pill_h / 2.0 + 2.0;
            if !overlaps_any(x0, y0, x1, y1, &occupied_boxes) {
                px = cx;
                py = cy;
                break;
            }
        }
        occupied_boxes.push((
            px - pill_w / 2.0 - 2.0,
            py - pill_h / 2.0 - 2.0,
            px + pill_w / 2.0 + 2.0,
            py + pill_h / 2.0 + 2.0,
        ));
        let _ = writeln!(
            svg,
            "  <g><title>{}</title><rect class=\"guard-pill\" x=\"{:.1}\" y=\"{:.1}\" width=\"{pill_w:.1}\" height=\"{pill_h:.1}\" rx=\"9\" stroke=\"{stroke}\"/><text class=\"guard-txt\" x=\"{px:.1}\" y=\"{:.1}\" text-anchor=\"middle\" fill=\"{stroke}\">{}</text></g>",
            escape_html(&full_guard),
            px - pill_w / 2.0,
            py - pill_h / 2.0,
            py + 3.5,
            escape_html(&label)
        );
    }

    // Footer legend
    let ly = canvas_h - 32.0;
    let _ = writeln!(
        svg,
        "  <rect class=\"hdr\" x=\"18\" y=\"{:.0}\" width=\"{:.0}\" height=\"40\" rx=\"8\"/>",
        canvas_h - 52.0,
        canvas_w - 36.0
    );
    let legend_items = [
        (36.0, "#64748b", "", "Unconditional (true)"),
        (220.0, "#f59e0b", " stroke-dasharray=\"6 3\"", "Skill / Apparatus Guard"),
        (430.0, "#f43f5e", " stroke-dasharray=\"5 3\"", "Seal / Breach / Warden Gate"),
        (670.0, "#a78bfa", " stroke-dasharray=\"4 3\"", "Shortcut / Puzzle / Key Guard"),
    ];
    for (lx, color, dash, text) in legend_items {
        let _ = writeln!(
            svg,
            "  <line x1=\"{lx:.0}\" y1=\"{ly:.0}\" x2=\"{:.0}\" y2=\"{ly:.0}\" stroke=\"{color}\" stroke-width=\"2.4\"{dash}/>",
            lx + 26.0
        );
        let _ = writeln!(
            svg,
            "  <text class=\"legend-txt\" x=\"{:.0}\" y=\"{:.0}\">{text}</text>",
            lx + 34.0,
            ly + 4.0
        );
    }

    let _ = writeln!(svg, "</svg>");
    svg
}


#[cfg(test)]
mod tests {
    use super::*;
    use jaquay_checker::{CheckConfig, check_program};
    use jaquay_ir::compile_program;
    use jaquay_lang::parse_program;

    #[test]
    fn render_svg_is_deterministic_well_formed_and_labels_conditional_guards() {
        let src = include_str!("../../../../examples/mini_jaquays/dungeon.jaq");
        let prog = compile_program(&parse_program(src).expect("parse")).expect("compile");
        let report = check_program(&prog, CheckConfig::default());
        let svg_a = render_svg(&prog, "examples/mini_jaquays/dungeon.jaq", &report, None);
        let svg_b = render_svg(&prog, "examples/mini_jaquays/dungeon.jaq", &report, None);
        assert_eq!(svg_a, svg_b, "render_svg must be byte-identical deterministic");
        assert!(svg_a.starts_with("<?xml version=\"1.0\""));
        assert!(svg_a.contains("<svg xmlns=\"http://www.w3.org/2000/svg\""));
        assert!(svg_a.trim_end().ends_with("</svg>"));
        assert!(svg_a.contains("START"));
        assert!(svg_a.contains("VERIFIED PASS"));
        assert!(svg_a.contains("guard-pill"), "conditional edges must render guard pills");
        for region in &prog.regions {
            assert!(
                svg_a.contains(&format!("data-region=\"{}\"", escape_html(region))),
                "missing region card for {region}"
            );
        }
    }
}
