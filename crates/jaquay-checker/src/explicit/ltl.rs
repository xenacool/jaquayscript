//! Explicit LTL + weak/strong fairness model checker via iterative Tarjan fair-SCC pruning.

use crate::{
    NavCache, PropertyReport, StateGraph, Verdict, bounded_unknown, check_invariant,
    eval_expr_on_cached, ltl_gba,
};
use jaquay_ir::{CompiledProgram, IrExpr, IrLtlProp, TransitionLabel, expr_uses_nav, replay_trace_from};
use jaquay_lang::{FairnessClause, FairnessKind};
use std::collections::{HashMap, HashSet, VecDeque};

// --- LTL + Weak/Strong Fairness via Iterative Tarjan Fair-SCC Pruning ---

/// Decides whether a transition label is an instance of a fairness action selector.
pub(crate) type Matcher<'a> = &'a dyn Fn(&TransitionLabel, &str) -> bool;

/// Selector forms: `Move(A->B)`, `Name`, `Name::Branch`, `Name(args)`, `Name(args)::Branch`.
/// A bare `Name` covers every argument tuple and branch (TLA+ fairness of `\E args: Name(args)`).
pub(crate) fn label_matches_selector(prog: &CompiledProgram, lbl: &TransitionLabel, selector: &str) -> bool {
    match lbl {
        TransitionLabel::Action {
            action_id,
            branch,
            args,
            picks,
        } => {
            let name = prog.actions[*action_id as usize].name.as_str();
            let Some(rest) = selector.strip_prefix(name) else {
                return false;
            };
            if rest.is_empty() {
                return true;
            }
            if let Some(b_sel) = rest.strip_prefix("::") {
                return branch.as_deref() == Some(b_sel);
            }
            if rest.starts_with('(') {
                if args.is_empty() {
                    return false;
                }
                let core = prog.format_label_core(lbl);
                if core == selector {
                    return true;
                }
                if let Some(b) = branch
                    && let Some(stripped) = core.strip_suffix(b.as_str())
                    && stripped.strip_suffix("::") == Some(selector)
                {
                    return true;
                }
                if !picks.is_empty() && prog.format_label(lbl) == selector {
                    return true;
                }
                return false;
            }
            if !picks.is_empty() {
                return prog.format_label(lbl) == selector;
            }
            false
        }
        TransitionLabel::Move { from, to } => {
            let Some(inner) = selector.strip_prefix("Move(").and_then(|s| s.strip_suffix(')'))
            else {
                return false;
            };
            let Some((f, t)) = inner.split_once("->") else {
                return false;
            };
            f == prog.regions[*from as usize] && t == prog.regions[*to as usize]
        }
        TransitionLabel::EnterDialogue { node_id, .. } => {
            selector
                .strip_prefix("Talk(")
                .and_then(|s| s.strip_suffix(')'))
                == Some(prog.nodes[*node_id as usize].title.as_str())
        }
        TransitionLabel::ChooseDialogue { .. } => {
            selector.starts_with("Choose(") && prog.format_label(lbl) == selector
        }
    }
}

fn action_enabled_in_state(matcher: Matcher<'_>, graph: &StateGraph, sid: usize, selector: &str) -> bool {
    graph.edges[sid].iter().any(|(lbl, _)| matcher(lbl, selector))
}

pub(crate) fn check_temporal(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    fairness: &[FairnessClause],
    prop: &IrLtlProp,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    let matcher = |l: &TransitionLabel, s: &str| label_matches_selector(prog, l, s);
    let mut holds = |e: &IrExpr| -> Vec<bool> {
        let uses_nav = expr_uses_nav(e);
        graph
            .states
            .iter()
            .enumerate()
            .map(|(sid, st)| eval_expr_on_cached(prog, st, sid, e, uses_nav, nav_cache))
            .collect()
    };
    match prop {
        IrLtlProp::Always(p) => {
            let mut rep = check_invariant(prog, graph, name, p, nav_cache);
            rep.kind = "temporal(always)".into();
            rep
        }
        IrLtlProp::Eventually(q) => {
            let kind = "temporal(eventually)";
            if graph.truncated {
                return bounded_unknown(name, kind);
            }
            // Fails iff a fair infinite run from any initial root stays inside ¬Q forever
            let not_q: Vec<bool> = holds(q).into_iter().map(|b| !b).collect();
            let starts: Vec<usize> = (0..graph.num_roots).filter(|&r| not_q[r]).collect();
            if starts.is_empty() {
                return pass_temporal(name, kind, graph.states.len());
            }
            let allowed = reachable_within_mask(graph, &starts, &not_q);
            match find_fair_cycle_or_stutter_mask(&matcher, graph, &allowed, fairness) {
                Some((entry_sid, cycle_labels)) => {
                    let (root_sid, stem) = bfs_path_within(graph, &starts, &not_q, entry_sid)
                        .unwrap_or((starts[0], Vec::new()));
                    build_lasso_failure_with_root(
                        prog,
                        graph,
                        name,
                        kind,
                        Some(root_sid),
                        entry_sid,
                        stem,
                        cycle_labels,
                    )
                }
                None => pass_temporal(name, kind, graph.states.len()),
            }
        }
        IrLtlProp::LeadsTo(p, q) => {
            let kind = "temporal(leads_to)";
            if graph.truncated {
                return bounded_unknown(name, kind);
            }
            // P ~> Q fails iff some reachable state satisfies P && !Q and can enter a fair run staying in !Q
            let not_q: Vec<bool> = holds(q).into_iter().map(|b| !b).collect();
            let p_sat = holds(p);
            let starts: Vec<usize> = (0..graph.states.len())
                .filter(|&i| not_q[i] && p_sat[i])
                .collect();
            if starts.is_empty() {
                return pass_temporal(name, kind, graph.states.len());
            }
            let allowed = reachable_within_mask(graph, &starts, &not_q);
            match find_fair_cycle_or_stutter_mask(&matcher, graph, &allowed, fairness) {
                Some((entry_sid, cycle_labels)) => {
                    // Stem: any path to a P∧¬Q state, then a ¬Q-only path to the fair cycle.
                    let stem = match bfs_path_within(graph, &starts, &not_q, entry_sid) {
                        Some((start, tail)) => {
                            let mut s = graph.trace_labels_to(start);
                            s.extend(tail);
                            s
                        }
                        None => graph.trace_labels_to(entry_sid),
                    };
                    build_lasso_failure(prog, graph, name, kind, entry_sid, stem, cycle_labels)
                }
                None => pass_temporal(name, kind, graph.states.len()),
            }
        }
        IrLtlProp::Until(p, q) | IrLtlProp::WeakUntil(p, q) => {
            let strong = matches!(prop, IrLtlProp::Until(..));
            let kind = if strong {
                "temporal(until)"
            } else {
                "temporal(weak_until)"
            };
            if graph.truncated {
                return bounded_unknown(name, kind);
            }
            let p_sat = holds(p);
            let q_sat = holds(q);
            check_until_on_graph(prog, graph, name, kind, strong, &p_sat, &q_sat, &matcher, fairness)
        }
        IrLtlProp::Formula(formula) => {
            let kind = "temporal(ltl)";
            if graph.truncated {
                return bounded_unknown(name, kind);
            }
            match ltl_gba::check_ltl_formula_gba(prog, graph, formula, fairness, holds) {
                ltl_gba::GbaCheckResult::Pass => pass_temporal(name, kind, graph.states.len()),
                ltl_gba::GbaCheckResult::Counterexample {
                    root_sid,
                    entry_sid,
                    stem_labels,
                    cycle_labels,
                } => build_lasso_failure_with_root(
                    prog,
                    graph,
                    name,
                    kind,
                    Some(root_sid),
                    entry_sid,
                    stem_labels,
                    cycle_labels,
                ),
                ltl_gba::GbaCheckResult::Bounded(reason) => PropertyReport {
                    name: name.into(),
                    kind: kind.into(),
                    verdict: Verdict::BoundedUnknown,
                    detail: format!(
                        "{reason}; failing closed per Hard-Core Invariant I5"
                    ),
                    trace: Vec::new(),
                    cycle: Vec::new(),
                    trace_replayed: false,
                },
            }
        }
    }
}

/// Outcome of the graph-level `P U Q` / `P W Q` check from state 0.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum UntilViolation {
    /// Finite-prefix violation: a path through `P ∧ ¬Q` states (labels) reaching a `¬P ∧ ¬Q` state.
    Prefix(Vec<TransitionLabel>),
    /// (strong until only) fair run staying in `P ∧ ¬Q` forever: (stem, entry, cycle).
    Lasso(Vec<TransitionLabel>, usize, Vec<TransitionLabel>),
}

/// Pure graph algorithm for until/weak-until (exposed to the differential oracle tests).
pub(crate) fn until_violation(
    graph: &StateGraph,
    strong: bool,
    p_sat: &[bool],
    q_sat: &[bool],
    matcher: Matcher<'_>,
    fairness: &[FairnessClause],
) -> Option<UntilViolation> {
    let active_roots: Vec<usize> = (0..graph.num_roots).filter(|&r| !q_sat[r]).collect();
    if active_roots.is_empty() {
        return None;
    }
    let region: Vec<bool> = (0..graph.states.len())
        .map(|i| p_sat[i] && !q_sat[i])
        .collect();
    if active_roots.iter().any(|&r| !region[r]) {
        return Some(UntilViolation::Prefix(Vec::new()));
    }
    // (a) Safety part: BFS inside P∧¬Q looking for a step into ¬P∧¬Q.
    let mut parent: HashMap<usize, (usize, TransitionLabel)> = HashMap::new();
    let mut seen = vec![false; graph.states.len()];
    let mut q = VecDeque::new();
    for &r in &active_roots {
        seen[r] = true;
        q.push_back(r);
    }
    while let Some(u) = q.pop_front() {
        for (lbl, v) in &graph.edges[u] {
            if !region[*v] && !q_sat[*v] {
                let mut labels = vec![lbl.clone()];
                let mut cur = u;
                while let Some((pu, pl)) = parent.get(&cur) {
                    labels.push(pl.clone());
                    cur = *pu;
                }
                labels.reverse();
                return Some(UntilViolation::Prefix(labels));
            }
            if region[*v] && !seen[*v] {
                seen[*v] = true;
                parent.insert(*v, (u, lbl.clone()));
                q.push_back(*v);
            }
        }
    }
    if !strong {
        return None;
    }
    // (b) Liveness part: a fair run from any active root that never leaves P∧¬Q (Q never happens).
    let allowed = reachable_within_mask(graph, &active_roots, &region);
    let (entry, cycle) = find_fair_cycle_or_stutter_mask(matcher, graph, &allowed, fairness)?;
    let stem = bfs_path_within(graph, &active_roots, &region, entry)
        .map(|(_, p)| p)
        .unwrap_or_default();
    Some(UntilViolation::Lasso(stem, entry, cycle))
}

#[allow(clippy::too_many_arguments)]
fn check_until_on_graph(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    kind: &str,
    strong: bool,
    p_sat: &[bool],
    q_sat: &[bool],
    matcher: Matcher<'_>,
    fairness: &[FairnessClause],
) -> PropertyReport {
    match until_violation(graph, strong, p_sat, q_sat, matcher, fairness) {
        None => pass_temporal(name, kind, graph.states.len()),
        Some(UntilViolation::Prefix(labels)) => {
            let root_state = (0..graph.num_roots)
                .map(|r| &graph.states[r])
                .find(|rs| replay_trace_from(prog, rs, &labels).is_ok())
                .unwrap_or(&graph.states[0]);
            let (trace, replayed) =
                graph.format_and_verify_trace_from(prog, root_state, &labels, false);
            PropertyReport {
                name: name.into(),
                kind: kind.into(),
                verdict: Verdict::Fail,
                detail: format!(
                    "until violated: the left operand fails after {} step(s) before the right operand ever held",
                    labels.len()
                ),
                trace,
                cycle: Vec::new(),
                trace_replayed: replayed,
            }
        }
        Some(UntilViolation::Lasso(stem, entry, cycle)) => {
            build_lasso_failure(prog, graph, name, kind, entry, stem, cycle)
        }
    }
}

#[cfg(test)]
pub(crate) fn reachable_within(graph: &StateGraph, starts: &[usize], allowed_pred: &[bool]) -> HashSet<usize> {
    reachable_within_mask(graph, starts, allowed_pred)
        .into_iter()
        .enumerate()
        .filter_map(|(i, b)| b.then_some(i))
        .collect()
}

pub(crate) fn reachable_within_mask(graph: &StateGraph, starts: &[usize], allowed_pred: &[bool]) -> Vec<bool> {
    let mut visited = vec![false; graph.states.len()];
    let mut q = VecDeque::new();
    for &s in starts {
        if allowed_pred[s] && !visited[s] {
            visited[s] = true;
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for &(_, v) in &graph.edges[u] {
            if allowed_pred[v] && !visited[v] {
                visited[v] = true;
                q.push_back(v);
            }
        }
    }
    visited
}

/// Multi-source BFS restricted to `allowed` states; returns `(start, labels)` of a shortest path
/// from some allowed start to `target` that never leaves `allowed`.
pub(crate) fn bfs_path_within(
    graph: &StateGraph,
    starts: &[usize],
    allowed: &[bool],
    target: usize,
) -> Option<(usize, Vec<TransitionLabel>)> {
    let mut parent: HashMap<usize, Option<(usize, TransitionLabel)>> = HashMap::new();
    let mut q = VecDeque::new();
    for &s in starts {
        if allowed[s] && !parent.contains_key(&s) {
            parent.insert(s, None);
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        if u == target {
            let mut labels = Vec::new();
            let mut cur = u;
            while let Some(Some((p, lbl))) = parent.get(&cur) {
                labels.push(lbl.clone());
                cur = *p;
            }
            labels.reverse();
            return Some((cur, labels));
        }
        for (lbl, v) in &graph.edges[u] {
            if allowed[*v] && !parent.contains_key(v) {
                parent.insert(*v, Some((u, lbl.clone())));
                q.push_back(*v);
            }
        }
    }
    None
}

/// Finds a fair non-trivial SCC (or fair terminal stutter state) within `sub_nodes`
/// using iterative Tarjan SCC pruning (Emerson-Lei algorithm for WF + SF).
pub(crate) fn find_fair_cycle_or_stutter(
    matcher: Matcher<'_>,
    graph: &StateGraph,
    sub_nodes: &HashSet<usize>,
    fairness: &[FairnessClause],
) -> Option<(usize, Vec<TransitionLabel>)> {
    let mut mask = vec![false; graph.states.len()];
    for &s in sub_nodes {
        mask[s] = true;
    }
    find_fair_cycle_or_stutter_mask(matcher, graph, &mask, fairness)
}

pub(crate) fn find_fair_cycle_or_stutter_mask(
    matcher: Matcher<'_>,
    graph: &StateGraph,
    sub_mask: &[bool],
    fairness: &[FairnessClause],
) -> Option<(usize, Vec<TransitionLabel>)> {
    let n = graph.states.len();
    // 1. Check terminal states (0 outgoing edges in full graph): they stutter forever.
    // A terminal state satisfies WF/SF(A) iff A is NOT enabled (always true since 0 outgoing edges!).
    let mut initial_nodes = Vec::new();
    for (s, &in_sub) in sub_mask.iter().enumerate() {
        if in_sub {
            if graph.edges[s].is_empty() {
                return Some((s, Vec::new()));
            }
            initial_nodes.push(s);
        }
    }
    if initial_nodes.is_empty() {
        return None;
    }

    // 2. Worklist of candidate subgraphs for Tarjan SCC fair-cycle pruning (dense indexing).
    let mut worklist: Vec<Vec<usize>> = vec![initial_nodes];
    let mut in_work = vec![false; n];
    let mut in_scc = vec![false; n];
    let mut index = vec![usize::MAX; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack = Vec::new();
    let mut call: Vec<(usize, usize)> = Vec::new();

    while let Some(nodes) = worklist.pop() {
        if nodes.is_empty() {
            continue;
        }
        for &u in &nodes {
            in_work[u] = true;
            index[u] = usize::MAX;
        }
        let sccs = tarjan_scc_dense(
            graph,
            &nodes,
            &in_work,
            &mut index,
            &mut low,
            &mut on_stack,
            &mut stack,
            &mut call,
        );
        for &u in &nodes {
            in_work[u] = false;
        }

        for scc in sccs {
            for &u in &scc {
                in_scc[u] = true;
            }
            // Must be a non-trivial SCC (at least one internal edge)
            let has_internal_edge = scc
                .iter()
                .any(|&u| graph.edges[u].iter().any(|(_, v)| in_scc[*v]));
            if !has_internal_edge {
                for &u in &scc {
                    in_scc[u] = false;
                }
                continue;
            }

            // Check every WF and SF constraint on this SCC
            let mut violated_wf = false;
            let mut sf_prune_nodes: Option<Vec<usize>> = None;

            for fc in fairness {
                let taken_inside = scc.iter().any(|&u| {
                    graph.edges[u]
                        .iter()
                        .any(|(lbl, v)| in_scc[*v] && matcher(lbl, &fc.action_selector))
                });
                if taken_inside {
                    continue;
                }
                match fc.kind {
                    FairnessKind::Weak => {
                        // Violates WF iff enabled in EVERY state of the SCC
                        let always_enabled = scc.iter().all(|&u| {
                            action_enabled_in_state(matcher, graph, u, &fc.action_selector)
                        });
                        if always_enabled {
                            violated_wf = true;
                            break;
                        }
                    }
                    FairnessKind::Strong => {
                        // Violates SF iff enabled in AT LEAST ONE state of the SCC.
                        // Prune all states where A is enabled and re-check remaining sub-SCCs.
                        let any_enabled = scc.iter().any(|&u| {
                            action_enabled_in_state(matcher, graph, u, &fc.action_selector)
                        });
                        if any_enabled {
                            let reduced: Vec<usize> = scc
                                .iter()
                                .copied()
                                .filter(|&u| {
                                    !action_enabled_in_state(matcher, graph, u, &fc.action_selector)
                                })
                                .collect();
                            sf_prune_nodes = Some(reduced);
                            break;
                        }
                    }
                }
            }

            if violated_wf {
                for &u in &scc {
                    in_scc[u] = false;
                }
                continue;
            }
            if let Some(reduced) = sf_prune_nodes {
                for &u in &scc {
                    in_scc[u] = false;
                }
                if !reduced.is_empty() {
                    worklist.push(reduced);
                }
                continue;
            }

            // Surviving SCC is a genuine fair counterexample! Extract a fair closed walk covering all fairness witnesses.
            let scc_set: HashSet<usize> = scc.iter().copied().collect();
            let entry = scc[0];
            let cycle = extract_fair_cycle_in_scc(matcher, graph, &scc_set, &scc, entry, fairness);
            return Some((entry, cycle));
        }
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn tarjan_scc_dense(
    graph: &StateGraph,
    nodes: &[usize],
    allowed: &[bool],
    index: &mut [usize],
    low: &mut [usize],
    on_stack: &mut [bool],
    stack: &mut Vec<usize>,
    call: &mut Vec<(usize, usize)>,
) -> Vec<Vec<usize>> {
    // Iterative Tarjan (no recursion => no stack overflow on large state graphs).
    let mut next = 0usize;
    let mut sccs = Vec::new();
    stack.clear();

    for &root in nodes {
        if index[root] != usize::MAX {
            continue;
        }
        call.clear();
        call.push((root, 0));
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&mut (v, ref mut ei)) = call.last_mut() {
            let succs = &graph.edges[v];
            if *ei < succs.len() {
                let w = succs[*ei].1;
                *ei += 1;
                if !allowed[w] {
                    continue;
                }
                let iw = index[w];
                if iw != usize::MAX {
                    if on_stack[w] && iw < low[v] {
                        low[v] = iw;
                    }
                } else {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    call.push((w, 0));
                }
            } else {
                call.pop();
                if let Some(&(parent, _)) = call.last()
                    && low[v] < low[parent]
                {
                    low[parent] = low[v];
                }
                if low[v] == index[v] {
                    let mut comp = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == v {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

fn shortest_path_in_scc(
    graph: &StateGraph,
    scc: &HashSet<usize>,
    from: usize,
    to: usize,
    require_nonempty: bool,
) -> Vec<TransitionLabel> {
    if from == to && !require_nonempty {
        return Vec::new();
    }
    let mut q = VecDeque::new();
    let mut parent: HashMap<usize, (usize, TransitionLabel)> = HashMap::new();
    for (lbl, nxt) in &graph.edges[from] {
        if !scc.contains(nxt) {
            continue;
        }
        if *nxt == to {
            return vec![lbl.clone()];
        }
        if !parent.contains_key(nxt) {
            parent.insert(*nxt, (from, lbl.clone()));
            q.push_back(*nxt);
        }
    }
    while let Some(u) = q.pop_front() {
        for (lbl, nxt) in &graph.edges[u] {
            if !scc.contains(nxt) {
                continue;
            }
            if *nxt == to {
                let mut rev = vec![lbl.clone()];
                let mut cur = u;
                while cur != from {
                    let (p, plbl) = &parent[&cur];
                    rev.push(plbl.clone());
                    cur = *p;
                }
                rev.reverse();
                return rev;
            }
            if !parent.contains_key(nxt) {
                parent.insert(*nxt, (u, lbl.clone()));
                q.push_back(*nxt);
            }
        }
    }
    Vec::new()
}

fn extract_fair_cycle_in_scc(
    matcher: Matcher<'_>,
    graph: &StateGraph,
    scc: &HashSet<usize>,
    scc_nodes: &[usize],
    start: usize,
    fairness: &[FairnessClause],
) -> Vec<TransitionLabel> {
    let mut cycle = Vec::new();
    let mut cur = start;

    for fc in fairness {
        // Prefer an internal edge satisfying `fc`; else visit a state in `scc` where `fc` is disabled.
        let mut witness_edge: Option<(usize, TransitionLabel, usize)> = None;
        for &u in scc_nodes {
            if let Some((lbl, v)) = graph.edges[u]
                .iter()
                .find(|(lbl, v)| scc.contains(v) && matcher(lbl, &fc.action_selector))
            {
                witness_edge = Some((u, lbl.clone(), *v));
                break;
            }
        }
        if let Some((u, lbl, v)) = witness_edge {
            cycle.extend(shortest_path_in_scc(graph, scc, cur, u, false));
            cycle.push(lbl);
            cur = v;
        } else if let Some(&disabling) = scc_nodes
            .iter()
            .find(|&&u| !action_enabled_in_state(matcher, graph, u, &fc.action_selector))
        {
            cycle.extend(shortest_path_in_scc(graph, scc, cur, disabling, false));
            cur = disabling;
        }
    }

    // Close the walk back to `start` (requiring at least one step if `cycle` is still empty).
    let need_nonempty = cycle.is_empty();
    cycle.extend(shortest_path_in_scc(graph, scc, cur, start, need_nonempty));
    cycle
}

fn build_lasso_failure(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    kind: &str,
    entry_sid: usize,
    stem_labels: Vec<TransitionLabel>,
    cycle_labels: Vec<TransitionLabel>,
) -> PropertyReport {
    build_lasso_failure_with_root(prog, graph, name, kind, None, entry_sid, stem_labels, cycle_labels)
}

#[allow(clippy::too_many_arguments)]
fn build_lasso_failure_with_root(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    kind: &str,
    root_sid: Option<usize>,
    entry_sid: usize,
    stem_labels: Vec<TransitionLabel>,
    cycle_labels: Vec<TransitionLabel>,
) -> PropertyReport {
    let mut full_labels = stem_labels.clone();
    full_labels.extend(cycle_labels.iter().cloned());
    // Replay from the exact failing root if supplied, otherwise find a matching root.
    let root_state = root_sid
        .and_then(|r| graph.states.get(r))
        .or_else(|| {
            (0..graph.num_roots)
                .map(|r| &graph.states[r])
                .find(|rs| replay_trace_from(prog, rs, &full_labels).is_ok())
        })
        .unwrap_or(&graph.states[0]);
    let (all_steps, replayed) =
        graph.format_and_verify_trace_from(prog, root_state, &full_labels, false);
    let stem_len = stem_labels.len() + 1;
    let stem = all_steps[..stem_len.min(all_steps.len())].to_vec();
    let cycle = if all_steps.len() > stem_len {
        all_steps[stem_len..].to_vec()
    } else {
        Vec::new()
    };
    let detail = if cycle.is_empty() {
        format!(
            "liveness violated: fair run reaches terminal state #{entry_sid} ({}) without satisfying target",
            prog.format_state(&graph.states[entry_sid])
        )
    } else {
        format!(
            "liveness violated: fair counterexample cycle of length {} rooted at state #{entry_sid}",
            cycle.len()
        )
    };
    PropertyReport {
        name: name.into(),
        kind: kind.into(),
        verdict: Verdict::Fail,
        detail,
        trace: stem,
        cycle,
        trace_replayed: replayed,
    }
}

fn pass_temporal(name: &str, kind: &str, states: usize) -> PropertyReport {
    PropertyReport {
        name: name.into(),
        kind: kind.into(),
        verdict: Verdict::Pass,
        detail: format!("verified (no fair counterexample cycle across {states} states)"),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

