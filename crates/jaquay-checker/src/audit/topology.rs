//! Legacy dungeon Jaquaying & spatial topology linter (Issue #27).
//!
//! Pure post-IR analysis over `CompiledProgram.regions`, `CompiledProgram.nav_edges`, and
//! reachable `StateGraph` transitions (zero grammar, IR, or kernel changes):
//! 1. Per-zone Jaquaying topology report (`lint_navmap_topology`):
//!    - Cyclomatic complexity (`E - V + 2*C`), Betti cycle rank (`E - V + C`), bridge-free degree,
//!      and hub-convergence loopback counts per region.
//!    - Gated shortcut hop-compression ratio (flagging low-value shortcuts saving <= 1 hop while
//!      distinguishing necessary progression gates).
//!    - Exact Menger entry-vector independence (min edge cut, min vertex cut via node-splitting
//!      Edmonds-Karp max-flow, and bounded simple-path diversity).
//!    - Macro-state navmesh deltas (edges opened/closed/inverted per navmap-guard state variable,
//!      flagging dead spatial flags and degrading fail-closed to `BoundedUnknown` on truncation).
//! 2. Cross-zone template-cloning detector (`lint_zone_diversity`):
//!    - Region-name-invariant canonical structural signatures, exact labeled graph isomorphism
//!      checking, and continuous structural similarity scoring across multi-zone dungeons.

use crate::{CheckOptions, StateGraph, Verdict};
use jaquay_ir::{
    BitSet256, CompiledProgram, EvalCtx, IrExpr, IrProperty, Value, eval_bool,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

const MAX_SIMPLE_PATHS: usize = 64;
const MAX_ISO_VERTICES: usize = 32;
const MAX_ISO_BACKTRACKS: usize = 100_000;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TopologyLintSeverity {
    Error,
    Warning,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TopologyLintFinding {
    pub code: String,
    pub severity: TopologyLintSeverity,
    pub verdict: Verdict,
    pub subject: String,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegionHubMetric {
    pub region: String,
    pub undirected_degree: usize,
    pub non_bridge_degree: usize,
    pub anchor_cycles_through: usize,
    pub is_anchor: bool,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ShortcutCompressionMetric {
    pub from: String,
    pub to: String,
    pub guard_vars: Vec<String>,
    pub is_bidirectional_pair: bool,
    pub hops_without_shortcut: Option<usize>,
    pub hops_saved: Option<usize>,
    pub compression_ratio: Option<f64>,
    pub anchor_hops_before: Option<usize>,
    pub anchor_hops_after: Option<usize>,
    pub classification: String,
    pub low_value: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntryVectorMetric {
    pub entrance: String,
    pub goal: String,
    pub directly_adjacent: bool,
    pub min_edge_cut: usize,
    pub min_vertex_cut: usize,
    pub simple_path_count: usize,
    pub simple_paths_capped: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SpatialVarDelta {
    pub var_name: String,
    pub referenced_edges: usize,
    pub edges_opened: usize,
    pub edges_closed: usize,
    pub edges_inverted: usize,
    pub verdict: Verdict,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PhaseNavDelta {
    pub from_phase: String,
    pub to_phase: String,
    pub edges_opened: usize,
    pub edges_closed: usize,
}

/// Region-name-invariant structural graph signature for cross-zone template-cloning detection.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TopologySignature {
    pub num_regions: usize,
    pub num_undirected_edges: usize,
    pub num_directed_edges: usize,
    pub connected_components: usize,
    pub cycle_rank: usize,
    pub num_gated_edges: usize,
    pub num_one_way_edges: usize,
    pub sorted_undirected_degrees: Vec<usize>,
    pub sorted_gated_degrees: Vec<usize>,
    pub sorted_one_way_out_degrees: Vec<usize>,
    pub sorted_shortcut_savings: Vec<usize>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologyLintReport {
    pub num_regions: usize,
    pub num_directed_edges: usize,
    pub num_undirected_edges: usize,
    pub connected_components: usize,
    pub cyclomatic_complexity: usize,
    pub cycle_rank: usize,
    pub non_trivial_cycle_count: usize,
    pub num_gated_edges: usize,
    pub num_one_way_edges: usize,
    pub anchor_region: Option<String>,
    pub anchor_loopbacks: usize,
    pub states_explored: usize,
    pub truncated: bool,
    pub hub_metrics: Vec<RegionHubMetric>,
    pub shortcuts: Vec<ShortcutCompressionMetric>,
    pub entry_vectors: Vec<EntryVectorMetric>,
    pub spatial_var_deltas: Vec<SpatialVarDelta>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub phase_nav_deltas: Vec<PhaseNavDelta>,
    pub signature: TopologySignature,
    pub findings: Vec<TopologyLintFinding>,
    pub overall_pass: bool,
    pub strict_pass: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ZoneTopologySummary {
    pub zone_name: String,
    pub num_regions: usize,
    pub num_undirected_edges: usize,
    pub cycle_rank: usize,
    pub cyclomatic_complexity: usize,
    pub num_gated_edges: usize,
    pub num_one_way_edges: usize,
    pub signature: TopologySignature,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ZoneSimilarityPair {
    pub zone_a: String,
    pub zone_b: String,
    pub isomorphic: bool,
    pub similarity: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub severity: Option<TopologyLintSeverity>,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ZoneDiversityReport {
    pub zones: Vec<ZoneTopologySummary>,
    pub pairs: Vec<ZoneSimilarityPair>,
    pub similarity_threshold: f64,
    pub overall_pass: bool,
    pub strict_pass: bool,
}

fn is_const_true(e: &IrExpr) -> bool {
    matches!(e, IrExpr::Const(Value::Bool(true)))
}

fn is_const_false(e: &IrExpr) -> bool {
    matches!(e, IrExpr::Const(Value::Bool(false)))
}

fn anchor_region_id(prog: &CompiledProgram) -> Option<usize> {
    if prog.regions.is_empty() {
        return None;
    }
    if let Some(vid) = prog.loc_var_id
        && let Value::Region(r) = prog.vars[vid as usize].init
        && (r as usize) < prog.regions.len()
    {
        return Some(r as usize);
    }
    Some(0)
}

/// Builds simple undirected adjacency lists (excluding self-loops and constant-false edges).
fn build_undirected_simple(prog: &CompiledProgram) -> (Vec<Vec<usize>>, BTreeSet<(usize, usize)>) {
    let n = prog.regions.len();
    let mut edge_set: BTreeSet<(usize, usize)> = BTreeSet::new();
    for e in &prog.nav_edges {
        if is_const_false(&e.guard) {
            continue;
        }
        let u = e.from as usize;
        let v = e.to as usize;
        if u == v || u >= n || v >= n {
            continue;
        }
        let pair = if u < v { (u, v) } else { (v, u) };
        edge_set.insert(pair);
    }
    let mut adj = vec![Vec::new(); n];
    for &(u, v) in &edge_set {
        adj[u].push(v);
        adj[v].push(u);
    }
    (adj, edge_set)
}

/// Tarjan's bridge-finding algorithm on a simple undirected graph.
/// Returns `(connected_components, bridges)`.
fn tarjan_bridges(n: usize, adj: &[Vec<usize>]) -> (usize, BTreeSet<(usize, usize)>) {
    let mut disc = vec![0usize; n];
    let mut low = vec![0usize; n];
    let mut timer = 0usize;
    let mut components = 0usize;
    let mut bridges = BTreeSet::new();

    #[allow(clippy::too_many_arguments)]
    fn dfs(
        u: usize,
        parent: Option<usize>,
        adj: &[Vec<usize>],
        disc: &mut [usize],
        low: &mut [usize],
        timer: &mut usize,
        bridges: &mut BTreeSet<(usize, usize)>,
    ) {
        *timer += 1;
        disc[u] = *timer;
        low[u] = *timer;
        for &v in &adj[u] {
            if Some(v) == parent {
                continue;
            }
            if disc[v] == 0 {
                dfs(v, Some(u), adj, disc, low, timer, bridges);
                low[u] = low[u].min(low[v]);
                if low[v] > disc[u] {
                    let pair = if u < v { (u, v) } else { (v, u) };
                    bridges.insert(pair);
                }
            } else {
                low[u] = low[u].min(disc[v]);
            }
        }
    }

    for i in 0..n {
        if disc[i] == 0 {
            components += 1;
            dfs(i, None, adj, &mut disc, &mut low, &mut timer, &mut bridges);
        }
    }
    (components, bridges)
}

/// Computes fundamental BFS-tree cycle participation counts per vertex starting from `anchor`.
/// Returns `(cycles_through_vertex, anchor_loopbacks)`.
fn bfs_fundamental_cycles(
    n: usize,
    adj: &[Vec<usize>],
    edge_set: &BTreeSet<(usize, usize)>,
    anchor: usize,
) -> (Vec<usize>, usize) {
    let mut parent: Vec<Option<usize>> = vec![None; n];
    let mut depth: Vec<usize> = vec![usize::MAX; n];
    let mut tree_edges: BTreeSet<(usize, usize)> = BTreeSet::new();

    // Order roots starting with anchor, then remaining components.
    let mut roots = Vec::with_capacity(n);
    if anchor < n {
        roots.push(anchor);
    }
    for i in 0..n {
        if i != anchor {
            roots.push(i);
        }
    }
    for root in roots {
        if depth[root] != usize::MAX {
            continue;
        }
        depth[root] = 0;
        let mut q = VecDeque::new();
        q.push_back(root);
        while let Some(u) = q.pop_front() {
            for &v in &adj[u] {
                if depth[v] == usize::MAX {
                    depth[v] = depth[u] + 1;
                    parent[v] = Some(u);
                    let pair = if u < v { (u, v) } else { (v, u) };
                    tree_edges.insert(pair);
                    q.push_back(v);
                }
            }
        }
    }

    let mut cycles_through = vec![0usize; n];
    let mut anchor_loopbacks = 0usize;
    for &(u, v) in edge_set {
        if tree_edges.contains(&(u, v)) {
            continue;
        }
        // Trace path in BFS tree from u and v up to their LCA.
        let mut a = u;
        let mut b = v;
        let mut cyc_verts = BTreeSet::new();
        cyc_verts.insert(a);
        cyc_verts.insert(b);
        while depth[a] > depth[b] {
            if let Some(p) = parent[a] {
                a = p;
                cyc_verts.insert(a);
            } else {
                break;
            }
        }
        while depth[b] > depth[a] {
            if let Some(p) = parent[b] {
                b = p;
                cyc_verts.insert(b);
            } else {
                break;
            }
        }
        while a != b {
            if let Some(pa) = parent[a] {
                a = pa;
                cyc_verts.insert(a);
            } else {
                break;
            }
            if let Some(pb) = parent[b] {
                b = pb;
                cyc_verts.insert(b);
            } else {
                break;
            }
        }
        for &w in &cyc_verts {
            cycles_through[w] += 1;
        }
        if cyc_verts.contains(&anchor) {
            anchor_loopbacks += 1;
        }
    }
    (cycles_through, anchor_loopbacks)
}

/// Shortest directed hop distance from `src` to `dst` in `adj`.
fn directed_bfs_dist(n: usize, adj: &[Vec<usize>], src: usize, dst: usize) -> Option<usize> {
    if src == dst {
        return Some(0);
    }
    let mut dist = vec![usize::MAX; n];
    dist[src] = 0;
    let mut q = VecDeque::new();
    q.push_back(src);
    while let Some(u) = q.pop_front() {
        let d = dist[u];
        for &v in &adj[u] {
            if dist[v] == usize::MAX {
                if v == dst {
                    return Some(d + 1);
                }
                dist[v] = d + 1;
                q.push_back(v);
            }
        }
    }
    None
}

/// Shortest directed distances from `src` to all vertices.
fn directed_bfs_all(n: usize, adj: &[Vec<usize>], src: usize) -> Vec<Option<usize>> {
    let mut dist = vec![None; n];
    if src >= n {
        return dist;
    }
    dist[src] = Some(0);
    let mut q = VecDeque::new();
    q.push_back(src);
    while let Some(u) = q.pop_front() {
        let d = dist[u].unwrap();
        for &v in &adj[u] {
            if dist[v].is_none() {
                dist[v] = Some(d + 1);
                q.push_back(v);
            }
        }
    }
    dist
}

/// Exact unit-capacity Edmonds-Karp max-flow between `s` and `t`.
fn unit_max_flow(n: usize, edges: &[(usize, usize)], s: usize, t: usize) -> usize {
    if s == t || s >= n || t >= n {
        return 0;
    }
    #[derive(Clone)]
    struct FlowEdge {
        to: usize,
        rev: usize,
        cap: usize,
    }
    let mut graph: Vec<Vec<FlowEdge>> = vec![Vec::new(); n];
    for &(u, v) in edges {
        if u == v || u >= n || v >= n {
            continue;
        }
        let rev_u = graph[v].len();
        let rev_v = graph[u].len();
        graph[u].push(FlowEdge {
            to: v,
            rev: rev_u,
            cap: 1,
        });
        graph[v].push(FlowEdge {
            to: u,
            rev: rev_v,
            cap: 0,
        });
    }

    let mut total_flow = 0usize;
    loop {
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; n];
        let mut visited = vec![false; n];
        visited[s] = true;
        let mut q = VecDeque::new();
        q.push_back(s);
        while let Some(u) = q.pop_front() {
            if u == t {
                break;
            }
            for (ei, e) in graph[u].iter().enumerate() {
                if !visited[e.to] && e.cap > 0 {
                    visited[e.to] = true;
                    parent[e.to] = Some((u, ei));
                    q.push_back(e.to);
                }
            }
        }
        if !visited[t] {
            break;
        }
        let mut cur = t;
        while let Some((u, ei)) = parent[cur] {
            let rev = graph[u][ei].rev;
            graph[u][ei].cap -= 1;
            graph[cur][rev].cap += 1;
            cur = u;
        }
        total_flow += 1;
    }
    total_flow
}

/// Exact Menger internally vertex-disjoint `s -> t` path count (min vertex cut) via node splitting.
fn min_vertex_cut_directed(n: usize, dir_edges: &[(usize, usize)], s: usize, t: usize) -> usize {
    if s == t || s >= n || t >= n {
        return 0;
    }
    let mut split_edges = Vec::with_capacity(n + dir_edges.len());
    for v in 0..n {
        if v != s && v != t {
            split_edges.push((2 * v, 2 * v + 1));
        }
    }
    for &(u, v) in dir_edges {
        if u != v && u < n && v < n {
            split_edges.push((2 * u + 1, 2 * v));
        }
    }
    unit_max_flow(2 * n, &split_edges, 2 * s + 1, 2 * t)
}

/// Bounded DFS counting distinct simple directed paths from `s` to `t` (up to `MAX_SIMPLE_PATHS`).
fn count_simple_paths(
    n: usize,
    adj: &[Vec<usize>],
    s: usize,
    t: usize,
) -> (usize, bool) {
    if s == t || s >= n || t >= n {
        return (0, false);
    }
    let mut visited = vec![false; n];
    visited[s] = true;
    let mut count = 0usize;
    let mut capped = false;

    fn dfs(
        u: usize,
        t: usize,
        adj: &[Vec<usize>],
        visited: &mut [bool],
        count: &mut usize,
        capped: &mut bool,
    ) {
        if *count >= MAX_SIMPLE_PATHS {
            *capped = true;
            return;
        }
        for &v in &adj[u] {
            if v == t {
                *count += 1;
                if *count >= MAX_SIMPLE_PATHS {
                    *capped = true;
                    return;
                }
            } else if !visited[v] {
                visited[v] = true;
                dfs(v, t, adj, visited, count, capped);
                visited[v] = false;
                if *capped {
                    return;
                }
            }
        }
    }

    dfs(s, t, adj, &mut visited, &mut count, &mut capped);
    (count, capped)
}

fn collect_expr_regions(e: &IrExpr, out: &mut BTreeSet<usize>) {
    e.visit_preorder(|node: &IrExpr| match node {
        IrExpr::At(r) | IrExpr::CanReach(r) => {
            out.insert(*r as usize);
        }
        _ => {}
    });
}

fn collect_ctl_regions(f: &jaquay_ir::IrCtlFormula, out: &mut BTreeSet<usize>) {
    use jaquay_ir::IrCtlFormula::*;
    match f {
        Atom(e) => collect_expr_regions(e, out),
        Not(a) | EX(a) | AX(a) | EF(a) | AF(a) | EG(a) | AG(a) => collect_ctl_regions(a, out),
        And(a, b) | Or(a, b) | Implies(a, b) | EU(a, b) | AU(a, b) | EW(a, b) | AW(a, b)
        | ER(a, b) | AR(a, b) => {
            collect_ctl_regions(a, out);
            collect_ctl_regions(b, out);
        }
    }
}

fn infer_goal_regions(
    prog: &CompiledProgram,
    anchor: usize,
    dir_adj: &[Vec<usize>],
    goal_override: Option<&str>,
) -> Result<Vec<usize>, String> {
    if let Some(gname) = goal_override {
        let Some(rid) = prog.regions.iter().position(|r| r == gname) else {
            return Err(format!("unknown --goal region '{gname}'"));
        };
        if rid == anchor {
            return Ok(Vec::new());
        }
        return Ok(vec![rid]);
    }

    let mut from_props = BTreeSet::new();
    for prop in &prog.properties {
        match prop {
            IrProperty::Reachable { expr, .. } => collect_expr_regions(expr, &mut from_props),
            IrProperty::NoSoftlock { formula, .. } => {
                if let Some((goal, _)) = crate::shared::extract_no_softlock_goal(formula) {
                    collect_expr_regions(&goal, &mut from_props);
                } else {
                    collect_ctl_regions(formula, &mut from_props);
                }
            }
            IrProperty::DeadlineFeasible {
                before_deadline_target,
                ..
            } => collect_expr_regions(before_deadline_target, &mut from_props),
            _ => {}
        }
    }
    from_props.remove(&anchor);
    if !from_props.is_empty() {
        return Ok(from_props.into_iter().collect());
    }

    // Fallback: deepest reachable region(s) by BFS distance from anchor.
    let dists = directed_bfs_all(prog.regions.len(), dir_adj, anchor);
    let max_d = dists
        .iter()
        .enumerate()
        .filter(|&(r, _)| r != anchor)
        .filter_map(|(_, d)| *d)
        .max();
    match max_d {
        Some(md) if md > 0 => Ok(dists
            .iter()
            .enumerate()
            .filter(|&(r, d)| r != anchor && *d == Some(md))
            .map(|(r, _)| r)
            .collect()),
        _ => Ok(Vec::new()),
    }
}

fn compute_shortcuts(
    prog: &CompiledProgram,
    anchor: Option<usize>,
) -> Vec<ShortcutCompressionMetric> {
    let n = prog.regions.len();
    let active_edges: Vec<(usize, &jaquay_ir::IrNavEdge)> = prog
        .nav_edges
        .iter()
        .enumerate()
        .filter(|(_, e)| !is_const_false(&e.guard) && e.from != e.to)
        .collect();

    // Full directed adjacency (all non-const-false edges) for anchor_hops_after.
    let mut full_adj = vec![Vec::new(); n];
    for &(_, e) in &active_edges {
        let u = e.from as usize;
        let v = e.to as usize;
        if !full_adj[u].contains(&v) {
            full_adj[u].push(v);
        }
    }

    let mut seen_sym_pair: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut out = Vec::new();

    for &(idx, e) in &active_edges {
        if is_const_true(&e.guard) {
            continue;
        }
        let u = e.from as usize;
        let v = e.to as usize;
        // Detect symmetric reverse edge with identical guard so `edge A <-> B when flag`
        // is reported once as a bidirectional shortcut rather than twice.
        let rev_idx = active_edges
            .iter()
            .find(|&&(j, re)| {
                j != idx && re.from as usize == v && re.to as usize == u && re.guard == e.guard
            })
            .map(|&(j, _)| j);
        let is_bidir = rev_idx.is_some();
        if is_bidir {
            let pair = if u < v { (u, v) } else { (v, u) };
            if !seen_sym_pair.insert(pair) {
                continue;
            }
        }

        // Build directed graph excluding this shortcut (and its symmetric twin if bidir).
        let mut adj_without = vec![Vec::new(); n];
        for &(j, oe) in &active_edges {
            if j == idx || Some(j) == rev_idx {
                continue;
            }
            let ou = oe.from as usize;
            let ov = oe.to as usize;
            if !adj_without[ou].contains(&ov) {
                adj_without[ou].push(ov);
            }
        }

        let hops_without = if is_bidir {
            // A bidirectional gated edge is only a redundant shortcut if BOTH endpoints can
            // already reach each other without it; if either direction is disconnected (e.g. a
            // gated vault entrance paired with a one-way exit drop), it is a progression gate.
            let d1 = directed_bfs_dist(n, &adj_without, u, v);
            let d2 = directed_bfs_dist(n, &adj_without, v, u);
            match (d1, d2) {
                (Some(a), Some(b)) => Some(a.min(b)),
                _ => None,
            }
        } else {
            directed_bfs_dist(n, &adj_without, u, v)
        };

        let hops_saved = hops_without.map(|d| d.saturating_sub(1));
        let compression_ratio = hops_without.map(|d| d as f64);
        let (classification, low_value) = match hops_saved {
            None => ("progression_gate".to_string(), false),
            Some(saved) if saved <= 1 => ("low_value_shortcut".to_string(), true),
            Some(_) => ("loopback_shortcut".to_string(), false),
        };

        let (anchor_hops_before, anchor_hops_after) = if let Some(a) = anchor {
            // For bidirectional shortcuts, measure anchor -> farther endpoint compression.
            let target = if is_bidir {
                let du = directed_bfs_dist(n, &adj_without, a, u);
                let dv = directed_bfs_dist(n, &adj_without, a, v);
                match (du, dv) {
                    (Some(x), Some(y)) if x > y => u,
                    (None, Some(_)) => u,
                    _ => v,
                }
            } else {
                v
            };
            (
                directed_bfs_dist(n, &adj_without, a, target),
                directed_bfs_dist(n, &full_adj, a, target),
            )
        } else {
            (None, None)
        };

        let guard_vars: Vec<String> = e
            .guard
            .read_var_mask()
            .iter_ones()
            .filter_map(|vid| prog.vars.get(vid as usize).map(|v| v.name.clone()))
            .collect();

        out.push(ShortcutCompressionMetric {
            from: prog.regions[u].clone(),
            to: prog.regions[v].clone(),
            guard_vars,
            is_bidirectional_pair: is_bidir,
            hops_without_shortcut: hops_without,
            hops_saved,
            compression_ratio,
            anchor_hops_before,
            anchor_hops_after,
            classification,
            low_value,
        });
    }
    out
}

fn compute_structural_signature(
    prog: &CompiledProgram,
    undir_adj: &[Vec<usize>],
    undir_edges: &BTreeSet<(usize, usize)>,
    components: usize,
    cycle_rank: usize,
    shortcuts: &[ShortcutCompressionMetric],
) -> (TopologySignature, usize, usize) {
    let n = prog.regions.len();
    let active_edges: Vec<&jaquay_ir::IrNavEdge> = prog
        .nav_edges
        .iter()
        .filter(|e| !is_const_false(&e.guard) && e.from != e.to)
        .collect();
    let dir_pairs: BTreeSet<(usize, usize)> = active_edges
        .iter()
        .map(|e| (e.from as usize, e.to as usize))
        .collect();

    let mut num_gated = 0usize;
    let mut num_one_way = 0usize;
    let mut gated_deg = vec![0usize; n];
    let mut one_way_out_deg = vec![0usize; n];

    for e in &active_edges {
        let u = e.from as usize;
        let v = e.to as usize;
        if !is_const_true(&e.guard) {
            num_gated += 1;
            gated_deg[u] += 1;
            gated_deg[v] += 1;
        }
        if !dir_pairs.contains(&(v, u)) {
            num_one_way += 1;
            one_way_out_deg[u] += 1;
        }
    }

    let mut sorted_undirected_degrees: Vec<usize> = undir_adj.iter().map(|v| v.len()).collect();
    sorted_undirected_degrees.sort_unstable();
    gated_deg.sort_unstable();
    one_way_out_deg.sort_unstable();
    let mut sorted_shortcut_savings: Vec<usize> =
        shortcuts.iter().filter_map(|s| s.hops_saved).collect();
    sorted_shortcut_savings.sort_unstable();

    let sig = TopologySignature {
        num_regions: n,
        num_undirected_edges: undir_edges.len(),
        num_directed_edges: active_edges.len(),
        connected_components: components,
        cycle_rank,
        num_gated_edges: num_gated,
        num_one_way_edges: num_one_way,
        sorted_undirected_degrees,
        sorted_gated_degrees: gated_deg,
        sorted_one_way_out_degrees: one_way_out_deg,
        sorted_shortcut_savings,
    };
    (sig, num_gated, num_one_way)
}

fn compute_spatial_var_and_phase_deltas(
    prog: &CompiledProgram,
    graph: &StateGraph,
) -> (Vec<SpatialVarDelta>, Vec<PhaseNavDelta>) {
    let mut var_edge_counts: BTreeMap<usize, usize> = BTreeMap::new();
    let mut edge_masks: Vec<BitSet256> = Vec::with_capacity(prog.nav_edges.len());
    for e in &prog.nav_edges {
        let mask = e.guard.read_var_mask();
        for vid in mask.iter_ones() {
            if Some(vid as u16) == prog.loc_var_id {
                continue;
            }
            *var_edge_counts.entry(vid as usize).or_insert(0) += 1;
        }
        edge_masks.push(mask);
    }

    // Evaluate all navmap edge guards across all reachable states.
    let num_states = graph.states.len();
    let num_edges = prog.nav_edges.len();
    let mut open_matrix: Vec<Vec<bool>> = Vec::with_capacity(num_states);
    for st in &graph.states {
        let mut row = Vec::with_capacity(num_edges);
        for e in &prog.nav_edges {
            let is_open = if is_const_true(&e.guard) {
                true
            } else if is_const_false(&e.guard) {
                false
            } else {
                eval_bool(&e.guard, EvalCtx::new(prog, st)).unwrap_or(false)
            };
            row.push(is_open);
        }
        open_matrix.push(row);
    }

    let mut opened_by: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    let mut closed_by: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
    let mut inverted_by: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();

    for (sid, edges) in graph.edges.iter().enumerate() {
        let s_vars = &graph.states[sid].vars;
        for &(_, nxt) in edges {
            if nxt == sid {
                continue;
            }
            let n_vars = &graph.states[nxt].vars;
            // Collect state vars whose value changed on this transition.
            let mut changed_vars = Vec::new();
            for &vid in var_edge_counts.keys() {
                if s_vars[vid] != n_vars[vid] {
                    changed_vars.push(vid);
                }
            }
            if changed_vars.is_empty() {
                continue;
            }
            for &vid in &changed_vars {
                let mut opened_this_step = false;
                let mut closed_this_step = false;
                for ei in 0..num_edges {
                    if !edge_masks[ei].contains(vid as u32) {
                        continue;
                    }
                    let before = open_matrix[sid][ei];
                    let after = open_matrix[nxt][ei];
                    if !before && after {
                        opened_by.entry(vid).or_default().insert(ei);
                        opened_this_step = true;
                    } else if before && !after {
                        closed_by.entry(vid).or_default().insert(ei);
                        closed_this_step = true;
                    }
                }
                if opened_this_step && closed_this_step {
                    for ei in 0..num_edges {
                        if edge_masks[ei].contains(vid as u32)
                            && open_matrix[sid][ei] != open_matrix[nxt][ei]
                        {
                            inverted_by.entry(vid).or_default().insert(ei);
                        }
                    }
                }
            }
        }
    }

    // Also account for nondeterministic `one_of` initial variables whose values differ across roots.
    for &vid in var_edge_counts.keys() {
        if prog.vars[vid].init_choices.len() > 1 {
            let mut ever_open = BTreeSet::new();
            let mut ever_closed = BTreeSet::new();
            for row in &open_matrix {
                for ei in 0..num_edges {
                    if edge_masks[ei].contains(vid as u32) {
                        if row[ei] {
                            ever_open.insert(ei);
                        } else {
                            ever_closed.insert(ei);
                        }
                    }
                }
            }
            for &ei in ever_open.intersection(&ever_closed) {
                opened_by.entry(vid).or_default().insert(ei);
            }
        }
    }

    let mut deltas = Vec::with_capacity(var_edge_counts.len());
    for (vid, ref_count) in var_edge_counts {
        let opened = opened_by.get(&vid).map_or(0, |s| s.len());
        let closed = closed_by.get(&vid).map_or(0, |s| s.len());
        let mut inv_set = inverted_by.remove(&vid).unwrap_or_default();
        if let (Some(os), Some(cs)) = (opened_by.get(&vid), closed_by.get(&vid)) {
            for &ei in os.intersection(cs) {
                inv_set.insert(ei);
            }
        }
        let inverted = inv_set.len();
        let var_name = prog.vars[vid].name.clone();

        let (verdict, detail) = if opened == 0 && closed == 0 {
            if graph.truncated {
                (
                    Verdict::BoundedUnknown,
                    format!(
                        "referenced by {ref_count} navmap edge(s), no flips observed before truncation ({num_states} states)"
                    ),
                )
            } else {
                (
                    Verdict::Fail,
                    format!(
                        "DEAD SPATIAL FLAG: '{var_name}' guards {ref_count} navmap edge(s) but never opens or closes any edge across all {num_states} reachable states"
                    ),
                )
            }
        } else {
            (
                Verdict::Pass,
                format!(
                    "guards {ref_count} edge(s): opens {opened}, closes {closed}, inverts {inverted}"
                ),
            )
        };
        deltas.push(SpatialVarDelta {
            var_name,
            referenced_edges: ref_count,
            edges_opened: opened,
            edges_closed: closed,
            edges_inverted: inverted,
            verdict,
            detail,
        });
    }

    // Optional bonus: phase transition navmap deltas if `phase` declarations exist.
    let mut phase_deltas = Vec::new();
    for ph in &prog.phases {
        let state_label = |st: &jaquay_ir::WorldState| -> String {
            let v = st.vars[ph.var_id as usize];
            if !ph.bands.is_empty()
                && let Value::Int(n) = v
                && let Some(b) = ph.bands.iter().find(|b| n >= b.lo && n <= b.hi)
            {
                return format!("{}:{}", ph.var_name, b.label);
            }
            format!(
                "{}={}",
                ph.var_name,
                prog.format_value(&prog.vars[ph.var_id as usize].ty, v)
            )
        };
        let labels: Vec<String> = graph.states.iter().map(state_label).collect();
        let mut pair_opened: BTreeMap<(String, String), BTreeSet<usize>> = BTreeMap::new();
        let mut pair_closed: BTreeMap<(String, String), BTreeSet<usize>> = BTreeMap::new();
        for (sid, edges) in graph.edges.iter().enumerate() {
            for &(_, nxt) in edges {
                if labels[sid] == labels[nxt] {
                    continue;
                }
                let key = (labels[sid].clone(), labels[nxt].clone());
                for (ei, (&b, &a)) in open_matrix[sid]
                    .iter()
                    .zip(open_matrix[nxt].iter())
                    .enumerate()
                    .take(num_edges)
                {
                    if !b && a {
                        pair_opened.entry(key.clone()).or_default().insert(ei);
                    } else if b && !a {
                        pair_closed.entry(key.clone()).or_default().insert(ei);
                    }
                }
            }
        }
        let mut all_pairs: BTreeSet<(String, String)> = BTreeSet::new();
        all_pairs.extend(pair_opened.keys().cloned());
        all_pairs.extend(pair_closed.keys().cloned());
        for (from_phase, to_phase) in all_pairs {
            let key = (from_phase.clone(), to_phase.clone());
            phase_deltas.push(PhaseNavDelta {
                from_phase,
                to_phase,
                edges_opened: pair_opened.get(&key).map_or(0, |s| s.len()),
                edges_closed: pair_closed.get(&key).map_or(0, |s| s.len()),
            });
        }
    }

    (deltas, phase_deltas)
}

/// Runs the per-zone Jaquaying & spatial topology linter on a compiled program.
pub fn lint_navmap_topology(
    prog: &CompiledProgram,
    opts: CheckOptions,
    goal_override: Option<&str>,
) -> Result<TopologyLintReport, String> {
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    lint_navmap_topology_on_graph(prog, &graph, goal_override)
}

/// Runs the per-zone Jaquaying & spatial topology linter reusing an already-explored `StateGraph`.
pub fn lint_navmap_topology_on_graph(
    prog: &CompiledProgram,
    graph: &StateGraph,
    goal_override: Option<&str>,
) -> Result<TopologyLintReport, String> {
    let n = prog.regions.len();
    let (undir_adj, undir_edges) = build_undirected_simple(prog);
    let (components, bridges) = tarjan_bridges(n, &undir_adj);
    let cycle_rank = undir_edges
        .len()
        .saturating_add(components)
        .saturating_sub(n);
    let cyclomatic_complexity = if n == 0 {
        0
    } else {
        undir_edges
            .len()
            .saturating_add(2 * components)
            .saturating_sub(n)
    };
    let anchor = anchor_region_id(prog);
    let (cycles_through, anchor_loopbacks) = match anchor {
        Some(a) => bfs_fundamental_cycles(n, &undir_adj, &undir_edges, a),
        None => (vec![0; n], 0),
    };

    let mut hub_metrics = Vec::with_capacity(n);
    for r in 0..n {
        let non_bridge = undir_adj[r]
            .iter()
            .filter(|&&nb| {
                let pair = if r < nb { (r, nb) } else { (nb, r) };
                !bridges.contains(&pair)
            })
            .count();
        hub_metrics.push(RegionHubMetric {
            region: prog.regions[r].clone(),
            undirected_degree: undir_adj[r].len(),
            non_bridge_degree: non_bridge,
            anchor_cycles_through: cycles_through[r],
            is_anchor: Some(r) == anchor,
        });
    }

    let shortcuts = compute_shortcuts(prog, anchor);
    let (signature, num_gated_edges, num_one_way_edges) =
        compute_structural_signature(prog, &undir_adj, &undir_edges, components, cycle_rank, &shortcuts);

    // Directed deduplicated edge list for min-cut & simple-path analysis.
    let mut dir_edge_set: BTreeSet<(usize, usize)> = BTreeSet::new();
    for e in &prog.nav_edges {
        if !is_const_false(&e.guard) && e.from != e.to {
            dir_edge_set.insert((e.from as usize, e.to as usize));
        }
    }
    let dir_edges: Vec<(usize, usize)> = dir_edge_set.iter().copied().collect();
    let mut dir_adj = vec![Vec::new(); n];
    for &(u, v) in &dir_edges {
        dir_adj[u].push(v);
    }

    let mut entry_vectors = Vec::new();
    if let Some(ent) = anchor {
        let goals = infer_goal_regions(prog, ent, &dir_adj, goal_override)?;
        for g in goals {
            let directly_adjacent = dir_edge_set.contains(&(ent, g));
            let min_edge_cut = unit_max_flow(n, &dir_edges, ent, g);
            let min_vertex_cut = min_vertex_cut_directed(n, &dir_edges, ent, g);
            let (simple_path_count, simple_paths_capped) = count_simple_paths(n, &dir_adj, ent, g);
            entry_vectors.push(EntryVectorMetric {
                entrance: prog.regions[ent].clone(),
                goal: prog.regions[g].clone(),
                directly_adjacent,
                min_edge_cut,
                min_vertex_cut,
                simple_path_count,
                simple_paths_capped,
            });
        }
    }

    let states_explored = graph.states.len();
    let truncated = graph.truncated;
    let (spatial_var_deltas, phase_nav_deltas) = compute_spatial_var_and_phase_deltas(prog, graph);

    // Assemble deterministic lint findings.
    let mut findings = Vec::new();
    if n >= 3 && cycle_rank == 0 {
        findings.push(TopologyLintFinding {
            code: "LinearCorridor".into(),
            severity: TopologyLintSeverity::Error,
            verdict: Verdict::Fail,
            subject: "navmap".into(),
            detail: format!(
                "navmap is a flat corridor/tree with {n} regions and cycle_rank=0 (zero loopback cycles)"
            ),
        });
    }
    for sc in &shortcuts {
        if sc.low_value {
            let arrow = if sc.is_bidirectional_pair { "<->" } else { "->" };
            findings.push(TopologyLintFinding {
                code: "LowValueShortcut".into(),
                severity: TopologyLintSeverity::Error,
                verdict: Verdict::Fail,
                subject: format!("{} {} {}", sc.from, arrow, sc.to),
                detail: format!(
                    "gated shortcut '{} {} {}' only saves {} hop(s) (detour={} hop(s)); consider deeper loopback compression (>= 2 hops saved)",
                    sc.from,
                    arrow,
                    sc.to,
                    sc.hops_saved.unwrap_or(0),
                    sc.hops_without_shortcut.unwrap_or(0),
                ),
            });
        }
    }
    if n >= 4 {
        for ev in &entry_vectors {
            if ev.min_edge_cut <= 1 || ev.min_vertex_cut <= 1 {
                findings.push(TopologyLintFinding {
                    code: "SingleEntryBottleneck".into(),
                    severity: TopologyLintSeverity::Warning,
                    verdict: Verdict::Fail,
                    subject: format!("{} -> {}", ev.entrance, ev.goal),
                    detail: format!(
                        "single-entry chokepoint from '{}' to '{}': min_edge_cut={}, min_vertex_cut={}, simple_paths={}{}",
                        ev.entrance,
                        ev.goal,
                        ev.min_edge_cut,
                        ev.min_vertex_cut,
                        ev.simple_path_count,
                        if ev.simple_paths_capped { "+" } else { "" },
                    ),
                });
            }
        }
    }
    for sv in &spatial_var_deltas {
        match sv.verdict {
            Verdict::Fail => findings.push(TopologyLintFinding {
                code: "DeadSpatialFlag".into(),
                severity: TopologyLintSeverity::Error,
                verdict: Verdict::Fail,
                subject: sv.var_name.clone(),
                detail: sv.detail.clone(),
            }),
            Verdict::BoundedUnknown => findings.push(TopologyLintFinding {
                code: "DeadSpatialFlag".into(),
                severity: TopologyLintSeverity::Error,
                verdict: Verdict::BoundedUnknown,
                subject: sv.var_name.clone(),
                detail: sv.detail.clone(),
            }),
            _ => {}
        }
    }

    let has_error = findings
        .iter()
        .any(|f| f.severity == TopologyLintSeverity::Error);
    let has_warning = findings
        .iter()
        .any(|f| f.severity == TopologyLintSeverity::Warning);

    Ok(TopologyLintReport {
        num_regions: n,
        num_directed_edges: signature.num_directed_edges,
        num_undirected_edges: undir_edges.len(),
        connected_components: components,
        cyclomatic_complexity,
        cycle_rank,
        non_trivial_cycle_count: cycle_rank,
        num_gated_edges,
        num_one_way_edges,
        anchor_region: anchor.map(|a| prog.regions[a].clone()),
        anchor_loopbacks,
        states_explored,
        truncated,
        hub_metrics,
        shortcuts,
        entry_vectors,
        spatial_var_deltas,
        phase_nav_deltas,
        signature,
        findings,
        overall_pass: !has_error,
        strict_pass: !has_error && !has_warning,
    })
}

/// Edge-pair structural bitmask for exact labeled graph isomorphism:
/// bit 0: unconditional `u -> v`, bit 1: gated `u -> v`,
/// bit 2: unconditional `v -> u`, bit 3: gated `v -> u`.
fn build_labeled_adj_matrix(prog: &CompiledProgram) -> Vec<Vec<u8>> {
    let n = prog.regions.len();
    let mut mat = vec![vec![0u8; n]; n];
    for e in &prog.nav_edges {
        if is_const_false(&e.guard) || e.from == e.to {
            continue;
        }
        let u = e.from as usize;
        let v = e.to as usize;
        if u >= n || v >= n {
            continue;
        }
        if is_const_true(&e.guard) {
            mat[u][v] |= 1;
            mat[v][u] |= 4;
        } else {
            mat[u][v] |= 2;
            mat[v][u] |= 8;
        }
    }
    mat
}

fn vertex_invariants(mat: &[Vec<u8>]) -> Vec<(usize, usize, usize, usize)> {
    let n = mat.len();
    let mut inv = Vec::with_capacity(n);
    for row in mat {
        let mut out_u = 0usize;
        let mut out_g = 0usize;
        let mut in_u = 0usize;
        let mut in_g = 0usize;
        for &bits in row {
            if bits & 1 != 0 {
                out_u += 1;
            }
            if bits & 2 != 0 {
                out_g += 1;
            }
            if bits & 4 != 0 {
                in_u += 1;
            }
            if bits & 8 != 0 {
                in_g += 1;
            }
        }
        inv.push((out_u, out_g, in_u, in_g));
    }
    inv
}

/// Exact backtracking labeled graph isomorphism check (invariant-pruned, region-name-independent).
fn graphs_isomorphic(a: &CompiledProgram, b: &CompiledProgram) -> bool {
    let n = a.regions.len();
    if n != b.regions.len() || n > MAX_ISO_VERTICES {
        return false;
    }
    if n == 0 {
        return true;
    }
    let mat_a = build_labeled_adj_matrix(a);
    let mat_b = build_labeled_adj_matrix(b);
    let inv_a = vertex_invariants(&mat_a);
    let inv_b = vertex_invariants(&mat_b);

    let mut sorted_a = inv_a.clone();
    let mut sorted_b = inv_b.clone();
    sorted_a.sort_unstable();
    sorted_b.sort_unstable();
    if sorted_a != sorted_b {
        return false;
    }

    // Order vertices in A by rarest invariant class first (MRV heuristic) for fast pruning.
    let mut freq: BTreeMap<(usize, usize, usize, usize), usize> = BTreeMap::new();
    for &k in &inv_a {
        *freq.entry(k).or_insert(0) += 1;
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by_key(|&u| (freq[&inv_a[u]], std::cmp::Reverse(inv_a[u])));

    let mut mapping: Vec<Option<usize>> = vec![None; n];
    let mut used_b = vec![false; n];
    let mut steps = 0usize;

    #[allow(clippy::too_many_arguments)]
    fn backtrack(
        pos: usize,
        order: &[usize],
        inv_a: &[(usize, usize, usize, usize)],
        inv_b: &[(usize, usize, usize, usize)],
        mat_a: &[Vec<u8>],
        mat_b: &[Vec<u8>],
        mapping: &mut [Option<usize>],
        used_b: &mut [bool],
        steps: &mut usize,
    ) -> bool {
        if pos == order.len() {
            return true;
        }
        *steps += 1;
        if *steps > MAX_ISO_BACKTRACKS {
            return false;
        }
        let u = order[pos];
        for v in 0..order.len() {
            if used_b[v] || inv_b[v] != inv_a[u] {
                continue;
            }
            let mut ok = true;
            for &prev_u in &order[..pos] {
                let prev_v = mapping[prev_u].unwrap();
                if mat_a[u][prev_u] != mat_b[v][prev_v] {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            mapping[u] = Some(v);
            used_b[v] = true;
            if backtrack(pos + 1, order, inv_a, inv_b, mat_a, mat_b, mapping, used_b, steps) {
                return true;
            }
            mapping[u] = None;
            used_b[v] = false;
        }
        false
    }

    backtrack(
        0,
        &order,
        &inv_a,
        &inv_b,
        &mat_a,
        &mat_b,
        &mut mapping,
        &mut used_b,
        &mut steps,
    )
}

fn histogram_cosine(a: &[usize], b: &[usize]) -> f64 {
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    let mut ma: BTreeMap<usize, f64> = BTreeMap::new();
    let mut mb: BTreeMap<usize, f64> = BTreeMap::new();
    for &x in a {
        *ma.entry(x).or_insert(0.0) += 1.0;
    }
    for &x in b {
        *mb.entry(x).or_insert(0.0) += 1.0;
    }
    let mut dot = 0.0;
    let mut na = 0.0;
    let mut nb = 0.0;
    for (&k, &va) in &ma {
        na += va * va;
        if let Some(&vb) = mb.get(&k) {
            dot += va * vb;
        }
    }
    for &vb in mb.values() {
        nb += vb * vb;
    }
    if na == 0.0 || nb == 0.0 {
        0.0
    } else {
        (dot / (na.sqrt() * nb.sqrt())).clamp(0.0, 1.0)
    }
}

fn ratio_sim(a: usize, b: usize) -> f64 {
    if a == 0 && b == 0 {
        1.0
    } else {
        (a.min(b) as f64) / (a.max(b) as f64)
    }
}

fn structural_similarity(a: &TopologySignature, b: &TopologySignature, isomorphic: bool) -> f64 {
    if isomorphic {
        return 1.0;
    }
    let scalar_sim = (ratio_sim(a.num_regions, b.num_regions)
        + ratio_sim(a.num_undirected_edges, b.num_undirected_edges)
        + ratio_sim(a.cycle_rank, b.cycle_rank)
        + ratio_sim(a.num_gated_edges, b.num_gated_edges)
        + ratio_sim(a.num_one_way_edges, b.num_one_way_edges))
        / 5.0;
    let deg_sim = histogram_cosine(&a.sorted_undirected_degrees, &b.sorted_undirected_degrees);
    let gate_sim = 0.5
        * (histogram_cosine(&a.sorted_gated_degrees, &b.sorted_gated_degrees)
            + histogram_cosine(&a.sorted_one_way_out_degrees, &b.sorted_one_way_out_degrees));
    (0.45 * scalar_sim + 0.30 * deg_sim + 0.25 * gate_sim).clamp(0.0, 1.0)
}

/// Runs the cross-zone structural template-cloning detector across multiple dungeon zones.
pub fn lint_zone_diversity(
    zones: &[(&str, &CompiledProgram)],
    similarity_threshold: f64,
) -> ZoneDiversityReport {
    let thresh = similarity_threshold.clamp(0.0, 1.0);
    let mut summaries = Vec::with_capacity(zones.len());

    for &(name, prog) in zones {
        let n = prog.regions.len();
        let (undir_adj, undir_edges) = build_undirected_simple(prog);
        let (components, _) = tarjan_bridges(n, &undir_adj);
        let cycle_rank = undir_edges
            .len()
            .saturating_add(components)
            .saturating_sub(n);
        let cyclomatic_complexity = if n == 0 {
            0
        } else {
            undir_edges
                .len()
                .saturating_add(2 * components)
                .saturating_sub(n)
        };
        let anchor = anchor_region_id(prog);
        let shortcuts = compute_shortcuts(prog, anchor);
        let (sig, num_gated, num_one_way) = compute_structural_signature(
            prog,
            &undir_adj,
            &undir_edges,
            components,
            cycle_rank,
            &shortcuts,
        );
        summaries.push(ZoneTopologySummary {
            zone_name: name.to_string(),
            num_regions: n,
            num_undirected_edges: undir_edges.len(),
            cycle_rank,
            cyclomatic_complexity,
            num_gated_edges: num_gated,
            num_one_way_edges: num_one_way,
            signature: sig,
        });
    }

    let mut pairs = Vec::new();
    let mut has_error = false;
    let mut has_warning = false;

    for i in 0..zones.len() {
        for j in (i + 1)..zones.len() {
            let (name_a, prog_a) = zones[i];
            let (name_b, prog_b) = zones[j];
            let iso = prog_a.regions.len() >= 3 && graphs_isomorphic(prog_a, prog_b);
            let sim = structural_similarity(&summaries[i].signature, &summaries[j].signature, iso);
            let (severity, detail) = if iso {
                has_error = true;
                (
                    Some(TopologyLintSeverity::Error),
                    format!(
                        "ISOMORPHIC DUNGEON TEMPLATE: '{}' and '{}' have exact graph isomorphism ({} regions, {} edges, cycle_rank={})",
                        name_a,
                        name_b,
                        summaries[i].num_regions,
                        summaries[i].num_undirected_edges,
                        summaries[i].cycle_rank,
                    ),
                )
            } else if sim >= thresh && prog_a.regions.len() >= 3 && prog_b.regions.len() >= 3 {
                has_warning = true;
                (
                    Some(TopologyLintSeverity::Warning),
                    format!(
                        "NEAR-IDENTICAL DUNGEON TEMPLATE: '{}' and '{}' structural similarity {:.1}% >= {:.1}%",
                        name_a,
                        name_b,
                        sim * 100.0,
                        thresh * 100.0,
                    ),
                )
            } else {
                (
                    None,
                    format!(
                        "distinct topologies ('{}' vs '{}', similarity {:.1}%)",
                        name_a,
                        name_b,
                        sim * 100.0
                    ),
                )
            };
            pairs.push(ZoneSimilarityPair {
                zone_a: name_a.to_string(),
                zone_b: name_b.to_string(),
                isomorphic: iso,
                similarity: sim,
                severity,
                detail,
            });
        }
    }

    ZoneDiversityReport {
        zones: summaries,
        pairs,
        similarity_threshold: thresh,
        overall_pass: !has_error,
        strict_pass: !has_error && !has_warning,
    }
}
