//! Minimum-playthrough set-cover & mutual-exclusivity conflict analyzer (`jaquay runs`, Issue #31).
//!
//! Computes exact single-run co-reachability (`EF(A && EF B) || EF(B && EF A)`), the
//! mutual-exclusivity conflict graph, and the minimum number of playthroughs (with concrete
//! `replay_trace_from`-verified witness traces) needed to cover all reachable targets.

use crate::clocks::{depth_from_root, eval_bool_cached, reconstruct_verified_trace};
use crate::{CheckOptions, NavCache, PropertyReport, StateGraph, TraceStep, Verdict};
use jaquay_ir::{CompiledProgram, IrExpr, IrProperty, TransitionLabel, expr_uses_nav, replay_trace_from};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

const MAX_EXACT_DP_TARGETS: usize = 16;
const MAX_DP_STATES: usize = 2_000_000;

#[derive(Debug, Clone, Copy)]
pub struct RunsConfig {
    pub max_states: usize,
}

impl Default for RunsConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TargetSummary {
    pub name: String,
    pub reachable: bool,
    pub reachable_states: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PairCoReachability {
    pub target_a: String,
    pub target_b: String,
    pub co_reachable: bool,
    /// `"both"` if `A && B` holds simultaneously, `"A->B"` or `"B->A"` if sequential, `"exclusive"` if incompatible.
    pub order: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConflictEdge {
    pub target_a: String,
    pub target_b: String,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PlaythroughWitness {
    pub run_index: usize,
    pub covered_targets: Vec<String>,
    pub trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RunsReport {
    pub states_explored: usize,
    pub truncated: bool,
    pub targets: Vec<TargetSummary>,
    pub reachable_target_count: usize,
    pub unreachable_targets: Vec<String>,
    pub pairs: Vec<PairCoReachability>,
    pub conflicts: Vec<ConflictEdge>,
    pub clique_lower_bound: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_runs: Option<usize>,
    pub exact_cover: bool,
    pub playthroughs: Vec<PlaythroughWitness>,
    pub overall_pass: bool,
}

fn backward_ef(graph: &StateGraph, targets: &[bool]) -> Vec<bool> {
    let n = graph.states.len();
    let mut can_reach = vec![false; n];
    let mut q = VecDeque::new();
    for (sid, &hit) in targets.iter().enumerate() {
        if hit {
            can_reach[sid] = true;
            q.push_back(sid);
        }
    }
    while let Some(u) = q.pop_front() {
        for &p in &graph.preds[u] {
            if !can_reach[p] {
                can_reach[p] = true;
                q.push_back(p);
            }
        }
    }
    can_reach
}

fn build_verified_stitched_trace(
    prog: &CompiledProgram,
    graph: &StateGraph,
    mid_sid: usize,
    suffix_edges: &[(TransitionLabel, usize)],
) -> (Vec<TraceStep>, bool) {
    let mut prefix: Vec<(usize, TransitionLabel)> = Vec::new();
    let mut cur = mid_sid;
    while let Some((pid, lbl)) = &graph.parent[cur] {
        prefix.push((cur, lbl.clone()));
        cur = *pid;
    }
    prefix.reverse();
    let root_state = &graph.states[cur];

    let mut labels: Vec<TransitionLabel> = Vec::with_capacity(prefix.len() + suffix_edges.len());
    let mut steps = vec![TraceStep {
        action: "<init>".into(),
        state_summary: prog.format_state(root_state),
    }];
    let mut final_sid = cur;
    for (sid, lbl) in prefix {
        steps.push(TraceStep {
            action: prog.format_label(&lbl),
            state_summary: prog.format_state(&graph.states[sid]),
        });
        labels.push(lbl);
        final_sid = sid;
    }
    for (lbl, sid) in suffix_edges {
        steps.push(TraceStep {
            action: prog.format_label(lbl),
            state_summary: prog.format_state(&graph.states[*sid]),
        });
        labels.push(lbl.clone());
        final_sid = *sid;
    }

    let replayed = replay_trace_from(prog, root_state, &labels)
        .is_ok_and(|(final_st, viol)| viol.is_none() && final_st == graph.states[final_sid]);
    (steps, replayed)
}

/// Shortest forward BFS from `start_sid` to any state where `target[sid]` is true.
fn shortest_path_to_mask(
    graph: &StateGraph,
    start_sid: usize,
    target: &[bool],
) -> Option<Vec<(TransitionLabel, usize)>> {
    if target[start_sid] {
        return Some(Vec::new());
    }
    let n = graph.states.len();
    let mut parent: Vec<Option<(usize, TransitionLabel)>> = vec![None; n];
    let mut visited = vec![false; n];
    visited[start_sid] = true;
    let mut q = VecDeque::new();
    q.push_back(start_sid);
    let mut found = None;
    while let Some(u) = q.pop_front() {
        for (lbl, v) in &graph.edges[u] {
            if !visited[*v] {
                visited[*v] = true;
                parent[*v] = Some((u, lbl.clone()));
                if target[*v] {
                    found = Some(*v);
                    break;
                }
                q.push_back(*v);
            }
        }
        if found.is_some() {
            break;
        }
    }
    let end_sid = found?;
    let mut rev = Vec::new();
    let mut cur = end_sid;
    while cur != start_sid {
        let (p, lbl) = parent[cur].clone()?;
        rev.push((lbl, cur));
        cur = p;
    }
    rev.reverse();
    Some(rev)
}

/// Finds the shortest single-run witness visiting both `mask_a` and `mask_b` (in either order).
/// Returns `Some((order_label, trace, replayed))`.
fn find_co_reachable_witness(
    prog: &CompiledProgram,
    graph: &StateGraph,
    mask_a: &[bool],
    mask_b: &[bool],
) -> Option<(String, Vec<TraceStep>, bool)> {
    let n = graph.states.len();
    // Fast check: simultaneous `A && B` at shallowest state.
    let mut best_both: Option<(usize, usize)> = None;
    for sid in 0..n {
        if mask_a[sid] && mask_b[sid] {
            let d = depth_from_root(graph, sid);
            if best_both.is_none_or(|(bd, _)| d < bd) {
                best_both = Some((d, sid));
            }
        }
    }
    if let Some((_, sid)) = best_both {
        let (trace, replayed) = reconstruct_verified_trace(prog, graph, sid);
        return Some(("both".into(), trace, replayed));
    }

    let ef_b = backward_ef(graph, mask_b);
    let ef_a = backward_ef(graph, mask_a);

    let mut best_mid: Option<(usize, usize, bool)> = None; // (depth, mid_sid, a_then_b)
    for sid in 0..n {
        if mask_a[sid] && ef_b[sid] {
            let d = depth_from_root(graph, sid);
            if best_mid.is_none_or(|(bd, _, _)| d < bd) {
                best_mid = Some((d, sid, true));
            }
        } else if mask_b[sid] && ef_a[sid] {
            let d = depth_from_root(graph, sid);
            if best_mid.is_none_or(|(bd, _, _)| d < bd) {
                best_mid = Some((d, sid, false));
            }
        }
    }
    let (_, mid_sid, a_then_b) = best_mid?;
    let target_second = if a_then_b { mask_b } else { mask_a };
    let suffix = shortest_path_to_mask(graph, mid_sid, target_second)?;
    let (trace, replayed) = build_verified_stitched_trace(prog, graph, mid_sid, &suffix);
    let order = if a_then_b { "A->B" } else { "B->A" }.to_string();
    Some((order, trace, replayed))
}

fn eval_predicate_mask(
    prog: &CompiledProgram,
    graph: &StateGraph,
    expr: &IrExpr,
    nav_cache: &mut NavCache,
) -> Vec<bool> {
    let uses_nav = expr_uses_nav(expr);
    let n = graph.states.len();
    let mut mask = vec![false; n];
    for (sid, slot) in mask.iter_mut().enumerate() {
        *slot = eval_bool_cached(prog, graph, sid, expr, uses_nav, nav_cache);
    }
    mask
}

/// Checks `IrProperty::CoReachable` on an explored explicit `StateGraph`.
pub(crate) fn check_co_reachable_explicit(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    expr_a: &IrExpr,
    expr_b: &IrExpr,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    let ma = eval_predicate_mask(prog, graph, expr_a, nav_cache);
    let mb = eval_predicate_mask(prog, graph, expr_b, nav_cache);
    if let Some((order, trace, replayed)) = find_co_reachable_witness(prog, graph, &ma, &mb) {
        return PropertyReport {
            name: name.into(),
            kind: "co_reachable".into(),
            verdict: Verdict::Pass,
            detail: format!("co-reachable in a single playthrough (order: {order})"),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        };
    }
    if graph.truncated {
        return PropertyReport {
            name: name.into(),
            kind: "co_reachable".into(),
            verdict: Verdict::BoundedUnknown,
            detail: format!(
                "exploration truncated at {} states before finding a single-run witness",
                graph.states.len()
            ),
            trace: Vec::new(),
            cycle: Vec::new(),
            trace_replayed: false,
        };
    }
    PropertyReport {
        name: name.into(),
        kind: "co_reachable".into(),
        verdict: Verdict::Fail,
        detail: format!(
            "MUTUAL EXCLUSIVITY CONFLICT: predicates are NEVER co-reachable in any single playthrough across all {} reachable states",
            graph.states.len()
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: false,
    }
}

/// Checks `IrProperty::MutuallyExclusive` on an explored explicit `StateGraph`.
pub(crate) fn check_mutually_exclusive_explicit(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    expr_a: &IrExpr,
    expr_b: &IrExpr,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    let ma = eval_predicate_mask(prog, graph, expr_a, nav_cache);
    let mb = eval_predicate_mask(prog, graph, expr_b, nav_cache);
    if let Some((order, trace, replayed)) = find_co_reachable_witness(prog, graph, &ma, &mb) {
        return PropertyReport {
            name: name.into(),
            kind: "mutually_exclusive".into(),
            verdict: Verdict::Fail,
            detail: format!(
                "MUTUAL EXCLUSIVITY VIOLATED: both predicates can be reached in one playthrough (order: {order})"
            ),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        };
    }
    if graph.truncated {
        return PropertyReport {
            name: name.into(),
            kind: "mutually_exclusive".into(),
            verdict: Verdict::BoundedUnknown,
            detail: format!(
                "no co-reachable witness found across {} explored states, but exploration truncated",
                graph.states.len()
            ),
            trace: Vec::new(),
            cycle: Vec::new(),
            trace_replayed: false,
        };
    }
    PropertyReport {
        name: name.into(),
        kind: "mutually_exclusive".into(),
        verdict: Verdict::Pass,
        detail: format!(
            "verified mutually exclusive across all {} reachable states",
            graph.states.len()
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

/// Exact max-clique size on the conflict graph (lower bound on minimum playthroughs).
fn max_clique_size(k: usize, conflict_adj: &[Vec<bool>]) -> usize {
    if k == 0 {
        return 0;
    }
    if k > 32 {
        // Simple greedy lower bound for large target sets.
        let mut best = 1usize;
        for start in 0..k {
            let mut clq = vec![start];
            for (v, row) in conflict_adj.iter().enumerate().take(k) {
                if v != start && clq.iter().all(|&u| row[u]) {
                    clq.push(v);
                }
            }
            best = best.max(clq.len());
        }
        return best;
    }
    let mut best = 0usize;
    let mut cand: Vec<usize> = (0..k).collect();
    fn expand(
        cur_size: usize,
        cand: &[usize],
        adj: &[Vec<bool>],
        best: &mut usize,
    ) {
        if cur_size > *best {
            *best = cur_size;
        }
        if cur_size + cand.len() <= *best {
            return;
        }
        for (idx, &v) in cand.iter().enumerate() {
            if cur_size + (cand.len() - idx) <= *best {
                return;
            }
            let next: Vec<usize> = cand[idx + 1..]
                .iter()
                .copied()
                .filter(|&w| adj[v][w])
                .collect();
            expand(cur_size + 1, &next, adj, best);
        }
    }
    expand(0, &cand, conflict_adj, &mut best);
    cand.clear();
    best
}

/// Exact bitmask reachability DP + exact minimum set-cover for `k <= MAX_EXACT_DP_TARGETS`.
/// Returns `Some(playthroughs)` if solved cleanly within `MAX_DP_STATES`, or `None` to trigger fallback.
fn solve_exact_min_runs(
    prog: &CompiledProgram,
    graph: &StateGraph,
    reachable_names: &[String],
    state_bits: &[u16],
) -> Option<Vec<PlaythroughWitness>> {
    let k = reachable_names.len();
    if k == 0 {
        return Some(Vec::new());
    }
    let full_mask: u16 = ((1u32 << k) - 1) as u16;

    // BFS over `(sid, covered_mask)` starting from all root states.
    type DpParentMap = HashMap<(usize, u16), Option<(usize, u16, TransitionLabel)>>;
    let mut dp_parent: DpParentMap = HashMap::new();
    let mut q: VecDeque<(usize, u16, usize)> = VecDeque::new();
    let mut best_for_mask: BTreeMap<u16, (usize, usize)> = BTreeMap::new(); // mask -> (depth, end_sid)

    for (sid, &m0) in state_bits.iter().enumerate().take(graph.states.len()) {
        if graph.parent[sid].is_none() && dp_parent.insert((sid, m0), None).is_none() {
            q.push_back((sid, m0, 0));
            if m0 != 0 {
                best_for_mask.entry(m0).or_insert((0, sid));
            }
        }
    }

    while let Some((u, m, depth)) = q.pop_front() {
        for (lbl, v) in &graph.edges[u] {
            let nm = m | state_bits[*v];
            if !dp_parent.contains_key(&(*v, nm)) {
                if dp_parent.len() >= MAX_DP_STATES {
                    return None;
                }
                dp_parent.insert((*v, nm), Some((u, m, lbl.clone())));
                if nm != 0 {
                    best_for_mask
                        .entry(nm)
                        .and_modify(|e| {
                            if depth + 1 < e.0 {
                                *e = (depth + 1, *v);
                            }
                        })
                        .or_insert((depth + 1, *v));
                }
                q.push_back((*v, nm, depth + 1));
            }
        }
    }

    // Filter to Pareto-maximal single-run masks (drop masks strictly dominated by a superset).
    let all_masks: Vec<u16> = best_for_mask.keys().copied().collect();
    let maximal_masks: Vec<u16> = all_masks
        .iter()
        .copied()
        .filter(|&m| !all_masks.iter().any(|&o| o != m && (m & o) == m))
        .collect();

    // Exact minimum set-cover via BFS on covered bitmask (each layer = +1 playthrough!).
    let mut cover_parent: HashMap<u16, (u16, u16)> = HashMap::new(); // next_cov -> (prev_cov, chosen_mask)
    let mut cq: VecDeque<u16> = VecDeque::new();
    cq.push_back(0);
    let mut found_full = false;
    while let Some(cov) = cq.pop_front() {
        if cov == full_mask {
            found_full = true;
            break;
        }
        // Branch only on masks covering the first uncovered bit (huge exact speedup without losing optimality!).
        let first_uncovered = (!cov & full_mask).trailing_zeros() as usize;
        let bit = 1u16 << first_uncovered;
        for &m in &maximal_masks {
            if (m & bit) == 0 {
                continue;
            }
            let ncov = cov | m;
            if ncov != cov && !cover_parent.contains_key(&ncov) {
                cover_parent.insert(ncov, (cov, m));
                cq.push_back(ncov);
            }
        }
    }
    if !found_full {
        return None;
    }

    // Reconstruct chosen run masks.
    let mut chosen_masks = Vec::new();
    let mut cur_cov = full_mask;
    while cur_cov != 0 {
        let (prev, m) = cover_parent[&cur_cov];
        chosen_masks.push(m);
        cur_cov = prev;
    }
    chosen_masks.reverse();

    // Reconstruct and kernel-replay each chosen single-run witness trace!
    let mut playthroughs = Vec::with_capacity(chosen_masks.len());
    for (run_idx, m) in chosen_masks.into_iter().enumerate() {
        let (_, end_sid) = best_for_mask[&m];
        let mut rev: Vec<(usize, TransitionLabel)> = Vec::new();
        let mut c_sid = end_sid;
        let mut c_m = m;
        while let Some(Some((p_sid, p_m, lbl))) = dp_parent.get(&(c_sid, c_m)) {
            rev.push((c_sid, lbl.clone()));
            c_sid = *p_sid;
            c_m = *p_m;
        }
        rev.reverse();
        let root_state = &graph.states[c_sid];
        let mut labels = Vec::with_capacity(rev.len());
        let mut steps = vec![TraceStep {
            action: "<init>".into(),
            state_summary: prog.format_state(root_state),
        }];
        let mut observed_mask = state_bits[c_sid];
        for (sid, lbl) in rev {
            observed_mask |= state_bits[sid];
            steps.push(TraceStep {
                action: prog.format_label(&lbl),
                state_summary: prog.format_state(&graph.states[sid]),
            });
            labels.push(lbl);
        }
        let replayed = observed_mask == m
            && replay_trace_from(prog, root_state, &labels)
                .is_ok_and(|(final_st, viol)| viol.is_none() && final_st == graph.states[end_sid]);
        let covered_targets: Vec<String> = (0..k)
            .filter(|&bit_i| (m & (1u16 << bit_i)) != 0)
            .map(|bit_i| reachable_names[bit_i].clone())
            .collect();
        playthroughs.push(PlaythroughWitness {
            run_index: run_idx + 1,
            covered_targets,
            trace: steps,
            trace_replayed: replayed,
        });
    }
    Some(playthroughs)
}

/// Greedy single-run witness cover fallback when `k > MAX_EXACT_DP_TARGETS` or DP state cap is hit.
fn solve_greedy_min_runs(
    prog: &CompiledProgram,
    graph: &StateGraph,
    reachable_names: &[String],
    target_masks: &[Vec<bool>],
) -> Vec<PlaythroughWitness> {
    let k = reachable_names.len();
    let n = graph.states.len();
    let mut uncovered: BTreeSet<usize> = (0..k).collect();
    let mut playthroughs = Vec::new();

    while let Some(&first_t) = uncovered.iter().next() {
        // Start with shortest path from root to `first_t`.
        let mut best_sid = None;
        for (sid, &hit) in target_masks[first_t].iter().enumerate().take(n) {
            if hit {
                let d = depth_from_root(graph, sid);
                if best_sid.is_none_or(|(bd, _)| d < bd) {
                    best_sid = Some((d, sid));
                }
            }
        }
        let Some((_, mut cur_sid)) = best_sid else {
            uncovered.remove(&first_t);
            continue;
        };
        let mut suffix_edges: Vec<(TransitionLabel, usize)> = Vec::new();
        let mut covered_this_run: BTreeSet<usize> = BTreeSet::new();

        // Mark everything already hit along prefix `root -> cur_sid`.
        {
            let mut walk = cur_sid;
            loop {
                for (t, tmask) in target_masks.iter().enumerate().take(k) {
                    if tmask[walk] {
                        covered_this_run.insert(t);
                    }
                }
                if let Some((p, _)) = graph.parent[walk] {
                    walk = p;
                } else {
                    break;
                }
            }
        }

        // Greedily chain additional uncovered targets reachable from `cur_sid`.
        loop {
            let mut any_uncov_mask = vec![false; n];
            let mut has_any = false;
            for &t in &uncovered {
                if !covered_this_run.contains(&t) {
                    for (sid, &hit) in target_masks[t].iter().enumerate().take(n) {
                        if hit {
                            any_uncov_mask[sid] = true;
                            has_any = true;
                        }
                    }
                }
            }
            if !has_any {
                break;
            }
            let Some(seg) = shortest_path_to_mask(graph, cur_sid, &any_uncov_mask) else {
                break;
            };
            if seg.is_empty() {
                break;
            }
            for (lbl, sid) in seg {
                for (t, tmask) in target_masks.iter().enumerate().take(k) {
                    if tmask[sid] {
                        covered_this_run.insert(t);
                    }
                }
                cur_sid = sid;
                suffix_edges.push((lbl, sid));
            }
        }

        // Reconstruct prefix up to first `mid_sid` (before `suffix_edges`).
        let first_mid = best_sid.unwrap().1;
        let (trace, replayed) = build_verified_stitched_trace(prog, graph, first_mid, &suffix_edges);
        for &t in &covered_this_run {
            uncovered.remove(&t);
        }
        let covered_targets: Vec<String> = covered_this_run
            .into_iter()
            .map(|t| reachable_names[t].clone())
            .collect();
        playthroughs.push(PlaythroughWitness {
            run_index: playthroughs.len() + 1,
            covered_targets,
            trace,
            trace_replayed: replayed,
        });
    }

    playthroughs
}

/// Runs the `#31` minimum-playthrough set-cover & mutual-exclusivity conflict analyzer.
pub fn audit_runs(
    prog: &CompiledProgram,
    cfg: RunsConfig,
    explicit_targets: Option<&[(String, IrExpr)]>,
) -> Result<RunsReport, String> {
    let resolved_targets: Vec<(String, IrExpr)> = if let Some(list) = explicit_targets {
        list.to_vec()
    } else if !prog.tags.is_empty() {
        prog.tags
            .iter()
            .map(|t| (t.name.clone(), t.expr.clone()))
            .collect()
    } else {
        prog.properties
            .iter()
            .filter_map(|p| match p {
                IrProperty::Reachable { name, expr } => Some((name.clone(), expr.clone())),
                _ => None,
            })
            .collect()
    };

    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_por: false,
        use_symmetry: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    let n = graph.states.len();
    let truncated = graph.truncated;
    let mut nav_cache = NavCache::new(n, prog.regions.len());

    let mut masks: Vec<Vec<bool>> = Vec::with_capacity(resolved_targets.len());
    let mut target_summaries = Vec::with_capacity(resolved_targets.len());
    let mut reachable_indices = Vec::new();
    let mut unreachable_targets = Vec::new();

    for (idx, (tname, texpr)) in resolved_targets.iter().enumerate() {
        let m = eval_predicate_mask(prog, &graph, texpr, &mut nav_cache);
        let mut count = 0usize;
        let mut best_sid: Option<(usize, usize)> = None;
        for (sid, &hit) in m.iter().enumerate() {
            if hit {
                count += 1;
                let d = depth_from_root(&graph, sid);
                if best_sid.is_none_or(|(bd, _)| d < bd) {
                    best_sid = Some((d, sid));
                }
            }
        }
        let reachable = count > 0;
        if reachable {
            reachable_indices.push(idx);
        } else {
            unreachable_targets.push(tname.clone());
        }
        let (witness_trace, trace_replayed) = if let Some((_, sid)) = best_sid {
            reconstruct_verified_trace(prog, &graph, sid)
        } else {
            (Vec::new(), false)
        };
        target_summaries.push(TargetSummary {
            name: tname.clone(),
            reachable,
            reachable_states: count,
            witness_trace,
            trace_replayed,
        });
        masks.push(m);
    }

    // Fail-closed on truncation: never report fake exclusivity or an unsound minimum run count.
    if truncated {
        return Ok(RunsReport {
            states_explored: n,
            truncated: true,
            targets: target_summaries,
            reachable_target_count: reachable_indices.len(),
            unreachable_targets,
            pairs: Vec::new(),
            conflicts: Vec::new(),
            clique_lower_bound: 0,
            min_runs: None,
            exact_cover: false,
            playthroughs: Vec::new(),
            overall_pass: false,
        });
    }

    // Pairwise co-reachability & conflict graph over all reachable targets.
    let k = reachable_indices.len();
    let mut conflict_adj = vec![vec![false; k]; k];
    let mut pairs = Vec::new();
    let mut conflicts = Vec::new();

    for i in 0..k {
        for j in (i + 1)..k {
            let ti = reachable_indices[i];
            let tj = reachable_indices[j];
            let name_a = &resolved_targets[ti].0;
            let name_b = &resolved_targets[tj].0;
            if let Some((order, trace, replayed)) =
                find_co_reachable_witness(prog, &graph, &masks[ti], &masks[tj])
            {
                pairs.push(PairCoReachability {
                    target_a: name_a.clone(),
                    target_b: name_b.clone(),
                    co_reachable: true,
                    order,
                    witness_trace: trace,
                    trace_replayed: replayed,
                });
            } else {
                conflict_adj[i][j] = true;
                conflict_adj[j][i] = true;
                pairs.push(PairCoReachability {
                    target_a: name_a.clone(),
                    target_b: name_b.clone(),
                    co_reachable: false,
                    order: "exclusive".into(),
                    witness_trace: Vec::new(),
                    trace_replayed: false,
                });
                conflicts.push(ConflictEdge {
                    target_a: name_a.clone(),
                    target_b: name_b.clone(),
                    detail: format!(
                        "'{}' and '{}' are mutually exclusive (cannot both occur in any single playthrough)",
                        name_a, name_b
                    ),
                });
            }
        }
    }

    let clique_lower_bound = max_clique_size(k, &conflict_adj);

    let reachable_names: Vec<String> = reachable_indices
        .iter()
        .map(|&ti| resolved_targets[ti].0.clone())
        .collect();
    let reachable_masks: Vec<Vec<bool>> = reachable_indices
        .iter()
        .map(|&ti| masks[ti].clone())
        .collect();

    let (playthroughs, exact_cover) = if k <= MAX_EXACT_DP_TARGETS {
        let mut state_bits = vec![0u16; n];
        for (bit_i, m) in reachable_masks.iter().enumerate() {
            let bit = 1u16 << bit_i;
            for (sid, &hit) in m.iter().enumerate() {
                if hit {
                    state_bits[sid] |= bit;
                }
            }
        }
        if let Some(runs) = solve_exact_min_runs(prog, &graph, &reachable_names, &state_bits) {
            (runs, true)
        } else {
            (
                solve_greedy_min_runs(prog, &graph, &reachable_names, &reachable_masks),
                false,
            )
        }
    } else {
        (
            solve_greedy_min_runs(prog, &graph, &reachable_names, &reachable_masks),
            false,
        )
    };

    let min_runs = Some(playthroughs.len());
    Ok(RunsReport {
        states_explored: n,
        truncated: false,
        targets: target_summaries,
        reachable_target_count: k,
        unreachable_targets,
        pairs,
        conflicts,
        clique_lower_bound,
        min_runs,
        exact_cover,
        playthroughs,
        overall_pass: true,
    })
}
