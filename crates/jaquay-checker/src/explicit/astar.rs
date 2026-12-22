//! A*-guided best-first reachability & counterexample search for JaquayScript.
//!
//! Hard-Core Contract:
//! - **Admissibility (`weight == 1`):** When no action/dialogue directly writes `loc`, the
//!   precomputed NavMap shortest-hop lower bound `nav_dist[loc][target_region]` combined with
//!   `1` for any unsatisfied goal is strictly admissible (`h(s) <= d*(s)`), guaranteeing
//!   minimum-length witnesses identical in length to BFS while expanding fewer states.
//! - **Weighted A* (`weight > 1`):** Combines NavMap hop distance with unsatisfied atomic
//!   conjunct count for rapid deep witness/counterexample hunting on large state spaces.
//! - **Replay & Fail-Closed Soundness (I5):** Every discovered witness or counterexample is
//!   independently replayed via `jaquay_ir::replay_trace_from` (`trace_replayed == true`).
//!   If exploration hits `max_states` without a conclusive witness/counterexample, universal
//!   properties report `Verdict::BoundedUnknown` (never promoted to `Pass`).

use crate::{CheckReport, PropertyReport, TraceStep, Verdict};
use jaquay_ir::{
    CompiledProgram, EvalCtx, IrExpr, IrProperty, TransitionLabel, Value, WorldState,
    current_region, eval_bool, eval_bool_with_nav, expr_uses_nav, open_nav_adjacency,
    replay_trace_from, step_all_enabled, step_preconditions_use_nav,
};
use jaquay_lang::BinaryOp;
use serde::{Deserialize, Serialize};
use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap, VecDeque};

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct AStarConfig {
    /// Fail-closed exploration cap per guided search.
    pub max_states: usize,
    /// Heuristic weight (`1` = exact admissible A*; `>= 2` = weighted A* for rapid deep bug hunting).
    pub weight: u32,
}

impl Default for AStarConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            weight: 1,
        }
    }
}

/// Precomputed all-pairs shortest hop distances on the static NavMap graph.
#[derive(Debug, Clone)]
pub struct NavDistanceTable {
    num_regions: usize,
    /// `dist[u * num_regions + v]` = minimum `Move` hops from `u` to `v` (`u32::MAX` if unreachable).
    dist: Vec<u32>,
    /// True if any action or dialogue instruction writes directly to `loc_var_id` (teleportation),
    /// in which case NavMap hop count is NOT a sound lower bound and must be disabled for `weight == 1`.
    loc_written_by_action: bool,
}

impl NavDistanceTable {
    pub fn build(prog: &CompiledProgram) -> Self {
        let n = prog.regions.len();
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for e in &prog.nav_edges {
            let u = e.from as usize;
            let v = e.to as usize;
            if u < n && v < n && u != v {
                adj[u].push(v);
            }
        }
        let mut dist = vec![u32::MAX; n * n];
        let mut q = VecDeque::new();
        for src in 0..n {
            dist[src * n + src] = 0;
            q.push_back(src);
            while let Some(u) = q.pop_front() {
                let du = dist[src * n + u];
                for &v in &adj[u] {
                    if dist[src * n + v] == u32::MAX {
                        dist[src * n + v] = du.saturating_add(1);
                        q.push_back(v);
                    }
                }
            }
        }
        let loc_written_by_action = prog.loc_var_id.is_some_and(|loc_vid| {
            let loc_bit = jaquay_ir::BitSet256::singleton(loc_vid as u32);
            prog.actions
                .iter()
                .any(|a| a.modifies_mask.intersects(loc_bit))
                || prog
                    .nodes
                    .iter()
                    .any(|node| node.modifies_mask.intersects(loc_bit))
        });
        Self {
            num_regions: n,
            dist,
            loc_written_by_action,
        }
    }

    #[inline]
    pub fn hop_distance(&self, from: u16, to: u16) -> u32 {
        let u = from as usize;
        let v = to as usize;
        if u >= self.num_regions || v >= self.num_regions {
            return 0;
        }
        self.dist[u * self.num_regions + v]
    }
}

/// Flattens top-level `A && B && C` conjuncts for heuristic scoring.
fn collect_conjuncts<'a>(expr: &'a IrExpr, out: &mut Vec<&'a IrExpr>) {
    match expr {
        IrExpr::Binary(BinaryOp::And, lhs, rhs) => {
            collect_conjuncts(lhs, out);
            collect_conjuncts(rhs, out);
        }
        other => out.push(other),
    }
}

/// Extracts all required region IDs appearing as top-level `at(R)` conjuncts.
fn required_regions(conjuncts: &[&IrExpr]) -> Vec<u16> {
    let mut out = Vec::new();
    for c in conjuncts {
        if let IrExpr::At(r) = c {
            out.push(*r);
        }
    }
    out
}

/// Heuristic estimate from `state` toward satisfying `goal_expr`.
///
/// - When `admissible_only == true` (`weight == 1`): guaranteed `h(s) <= d*(s)`!
/// - When `admissible_only == false` (`weight > 1`): adds unsatisfied conjunct count + missing set
///   element count for aggressive goal steering on large state spaces.
#[allow(clippy::too_many_arguments)]
fn evaluate_heuristic(
    prog: &CompiledProgram,
    state: &WorldState,
    goal_expr: &IrExpr,
    conjuncts: &[&IrExpr],
    req_regions: &[u16],
    nav_table: &NavDistanceTable,
    goal_uses_nav: bool,
    admissible_only: bool,
) -> u32 {
    let satisfied = eval_expr_goal(prog, state, goal_expr, goal_uses_nav);
    if satisfied {
        return 0;
    }

    let mut nav_lb = 0u32;
    if !nav_table.loc_written_by_action
        && let Some(cur_r) = current_region(prog, state)
    {
        for &target_r in req_regions {
            let d = nav_table.hop_distance(cur_r, target_r);
            if d != u32::MAX {
                nav_lb = nav_lb.max(d);
            }
        }
    }

    if admissible_only {
        return nav_lb.max(1);
    }

    // Weighted A* steering: count unsatisfied conjuncts + missing set-membership terms.
    let mut unsat = 0u32;
    for c in conjuncts {
        if !eval_expr_goal(prog, state, c, goal_uses_nav) {
            unsat = unsat.saturating_add(1);
            // Extra guidance when `elem in set_var` is false or `card(set_var) == N`.
            if let IrExpr::Binary(BinaryOp::Eq, lhs, rhs) = c
                && let (IrExpr::Card(inner), IrExpr::Const(Value::Int(target))) =
                    (lhs.as_ref(), rhs.as_ref())
                && let IrExpr::Var(vid) = inner.as_ref()
                && let Some(Value::Set(bits)) = state.vars.get(*vid as usize)
            {
                let cur = bits.count_ones() as i64;
                if *target > cur {
                    unsat = unsat.saturating_add((*target - cur) as u32);
                }
            }
        }
    }
    nav_lb.saturating_add(unsat.max(1))
}

fn eval_expr_goal(
    prog: &CompiledProgram,
    state: &WorldState,
    expr: &IrExpr,
    uses_nav: bool,
) -> bool {
    if uses_nav {
        if let Ok(adj) = open_nav_adjacency(prog, state) {
            eval_bool_with_nav(expr, EvalCtx::new(prog, state), Some(&adj)).unwrap_or(false)
        } else {
            false
        }
    } else {
        eval_bool(expr, EvalCtx::new(prog, state)).unwrap_or(false)
    }
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct OpenEntry {
    f: u32,
    g: u32,
    sid: usize,
}

impl Ord for OpenEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        // Min-heap by `(f, g, sid)` for deterministic tie-breaking.
        other
            .f
            .cmp(&self.f)
            .then_with(|| other.g.cmp(&self.g))
            .then_with(|| other.sid.cmp(&self.sid))
    }
}

impl PartialOrd for OpenEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Result of a single A*-guided goal search.
#[derive(Debug, Clone)]
pub struct AStarSearchResult {
    pub found: bool,
    pub truncated: bool,
    pub states_expanded: usize,
    pub states_discovered: usize,
    pub transitions_explored: usize,
    pub trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub steps_to_goal: Option<usize>,
}

/// Runs deterministic A* (exact when `cfg.weight == 1`, weighted when `cfg.weight > 1`)
/// searching from `prog.initial_states()` for a reachable state where `goal_expr` holds
/// (or `!goal_expr` when `invert_goal == true`).
pub fn search_goal_astar(
    prog: &CompiledProgram,
    goal_expr: &IrExpr,
    invert_goal: bool,
    cfg: AStarConfig,
) -> AStarSearchResult {
    let nav_table = NavDistanceTable::build(prog);
    let effective_expr_owned;
    let target_expr: &IrExpr = if invert_goal {
        effective_expr_owned = IrExpr::Unary(jaquay_lang::UnaryOp::Not, Box::new(goal_expr.clone()));
        &effective_expr_owned
    } else {
        goal_expr
    };
    let mut conjuncts = Vec::new();
    collect_conjuncts(target_expr, &mut conjuncts);
    let req_regions = required_regions(&conjuncts);
    let goal_uses_nav = expr_uses_nav(target_expr);
    let admissible_only = cfg.weight <= 1;
    let weight = cfg.weight.max(1);
    let _full_nav = step_preconditions_use_nav(prog);

    let roots = prog.initial_states();
    let mut states: Vec<WorldState> = Vec::new();
    let mut state_ids: HashMap<WorldState, usize> = HashMap::new();
    let mut g_score: Vec<u32> = Vec::new();
    let mut parent: Vec<Option<(usize, TransitionLabel)>> = Vec::new();
    let mut root_of: Vec<usize> = Vec::new();
    let mut heap: BinaryHeap<OpenEntry> = BinaryHeap::new();
    let mut truncated = false;

    for r in roots {
        if state_ids.contains_key(&r) {
            continue;
        }
        if states.len() >= cfg.max_states {
            truncated = true;
            break;
        }
        let id = states.len();
        let h = evaluate_heuristic(
            prog,
            &r,
            target_expr,
            &conjuncts,
            &req_regions,
            &nav_table,
            goal_uses_nav,
            admissible_only,
        );
        states.push(r.clone());
        state_ids.insert(r, id);
        g_score.push(0);
        parent.push(None);
        root_of.push(id);
        heap.push(OpenEntry {
            f: h.saturating_mul(weight),
            g: 0,
            sid: id,
        });
    }

    let mut states_expanded = 0usize;
    let mut transitions_explored = 0usize;

    while let Some(entry) = heap.pop() {
        let sid = entry.sid;
        if entry.g > g_score[sid] {
            continue;
        }
        states_expanded += 1;

        if eval_expr_goal(prog, &states[sid], target_expr, goal_uses_nav) {
            let (trace, replayed, len) = reconstruct_and_verify_trace(
                prog,
                &states,
                &parent,
                root_of[sid],
                sid,
            );
            return AStarSearchResult {
                found: true,
                truncated,
                states_expanded,
                states_discovered: states.len(),
                transitions_explored,
                trace,
                trace_replayed: replayed,
                steps_to_goal: Some(len),
            };
        }

        let next_steps = step_all_enabled(prog, &states[sid]);
        for step in next_steps {
            transitions_explored += 1;
            if step.violation.is_some() {
                continue;
            }
            let cand_g = entry.g.saturating_add(1);
            if let Some(&existing_id) = state_ids.get(&step.next_state) {
                if cand_g < g_score[existing_id] {
                    g_score[existing_id] = cand_g;
                    parent[existing_id] = Some((sid, step.label));
                    root_of[existing_id] = root_of[sid];
                    let h = evaluate_heuristic(
                        prog,
                        &states[existing_id],
                        target_expr,
                        &conjuncts,
                        &req_regions,
                        &nav_table,
                        goal_uses_nav,
                        admissible_only,
                    );
                    heap.push(OpenEntry {
                        f: cand_g.saturating_add(h.saturating_mul(weight)),
                        g: cand_g,
                        sid: existing_id,
                    });
                }
            } else {
                if states.len() >= cfg.max_states {
                    truncated = true;
                    continue;
                }
                let nid = states.len();
                let h = evaluate_heuristic(
                    prog,
                    &step.next_state,
                    target_expr,
                    &conjuncts,
                    &req_regions,
                    &nav_table,
                    goal_uses_nav,
                    admissible_only,
                );
                let next_st = step.next_state;
                states.push(next_st.clone());
                state_ids.insert(next_st, nid);
                g_score.push(cand_g);
                parent.push(Some((sid, step.label)));
                root_of.push(root_of[sid]);
                heap.push(OpenEntry {
                    f: cand_g.saturating_add(h.saturating_mul(weight)),
                    g: cand_g,
                    sid: nid,
                });
            }
        }
    }

    AStarSearchResult {
        found: false,
        truncated,
        states_expanded,
        states_discovered: states.len(),
        transitions_explored,
        trace: Vec::new(),
        trace_replayed: true,
        steps_to_goal: None,
    }
}

fn reconstruct_and_verify_trace(
    prog: &CompiledProgram,
    states: &[WorldState],
    parent: &[Option<(usize, TransitionLabel)>],
    root_sid: usize,
    target_sid: usize,
) -> (Vec<TraceStep>, bool, usize) {
    let mut rev_labels = Vec::new();
    let mut cur = target_sid;
    while let Some((p, lbl)) = &parent[cur] {
        rev_labels.push(lbl.clone());
        cur = *p;
    }
    rev_labels.reverse();

    let root_state = &states[root_sid];
    let replayed = matches!(replay_trace_from(prog, root_state, &rev_labels), Ok((_, None)));

    let mut steps = Vec::with_capacity(rev_labels.len() + 1);
    let mut sim_state = root_state.clone();
    steps.push(TraceStep {
        action: "<init>".into(),
        state_summary: prog.format_state(&sim_state),
    });
    for lbl in &rev_labels {
        let enabled = step_all_enabled(prog, &sim_state);
        if let Some(m) = enabled.into_iter().find(|s| &s.label == lbl) {
            sim_state = m.next_state;
            steps.push(TraceStep {
                action: prog.format_label(lbl),
                state_summary: prog.format_state(&sim_state),
            });
        } else {
            break;
        }
    }
    let len = rev_labels.len();
    (steps, replayed, len)
}

/// Checks `reachable` and `invariant` properties using A*-guided search, falling back cleanly
/// to fail-closed `BoundedUnknown` on any CTL/LTL/temporal property or truncated search.
///
/// Designed for rapid witness/bug discovery on state spaces too large for full BFS; when a
/// complete exhaustive proof of CTL/LTL is required, pair with full BFS/ROBBD/`check-zones`.
pub fn check_program_guided(prog: &CompiledProgram, cfg: AStarConfig) -> CheckReport {
    let mut properties = Vec::new();
    let mut max_discovered = 0usize;
    let mut total_transitions = 0usize;
    let mut any_truncated = false;

    for prop in &prog.properties {
        match prop {
            IrProperty::Reachable { name, expr } => {
                let res = search_goal_astar(prog, expr, false, cfg);
                max_discovered = max_discovered.max(res.states_discovered);
                total_transitions = total_transitions.saturating_add(res.transitions_explored);
                any_truncated |= res.truncated;
                let (verdict, detail) = if res.found {
                    (
                        Verdict::Pass,
                        format!(
                            "A* (w={}) witness found in {} step(s) (expanded {} / discovered {} states)",
                            cfg.weight.max(1),
                            res.steps_to_goal.unwrap_or(0),
                            res.states_expanded,
                            res.states_discovered
                        ),
                    )
                } else if res.truncated {
                    (
                        Verdict::BoundedUnknown,
                        format!(
                            "A* hit max_states={} without finding witness (fail-closed)",
                            cfg.max_states
                        ),
                    )
                } else {
                    (
                        Verdict::Fail,
                        format!(
                            "A* exhausted all {} reachable states without finding witness",
                            res.states_discovered
                        ),
                    )
                };
                properties.push(PropertyReport {
                    name: name.clone(),
                    kind: "reachable".into(),
                    verdict,
                    detail,
                    trace: res.trace,
                    cycle: Vec::new(),
                    trace_replayed: res.trace_replayed,
                });
            }
            IrProperty::Invariant { name, expr } => {
                let res = search_goal_astar(prog, expr, true, cfg);
                max_discovered = max_discovered.max(res.states_discovered);
                total_transitions = total_transitions.saturating_add(res.transitions_explored);
                any_truncated |= res.truncated;
                let (verdict, detail) = if res.found {
                    (
                        Verdict::Fail,
                        format!(
                            "A* (w={}) found invariant counterexample in {} step(s) (expanded {} states)",
                            cfg.weight.max(1),
                            res.steps_to_goal.unwrap_or(0),
                            res.states_expanded
                        ),
                    )
                } else if res.truncated {
                    (
                        Verdict::BoundedUnknown,
                        format!(
                            "A* hit max_states={} without counterexample (fail-closed)",
                            cfg.max_states
                        ),
                    )
                } else {
                    (
                        Verdict::Pass,
                        format!(
                            "A* verified invariant across all {} reachable states",
                            res.states_discovered
                        ),
                    )
                };
                properties.push(PropertyReport {
                    name: name.clone(),
                    kind: "invariant".into(),
                    verdict,
                    detail,
                    trace: res.trace,
                    cycle: Vec::new(),
                    trace_replayed: res.trace_replayed,
                });
            }
            IrProperty::DeadlockFree { name, .. }
            | IrProperty::TransitionInvariant { name, .. }
            | IrProperty::NoSoftlock { name, .. }
            | IrProperty::Ctl { name, .. }
            | IrProperty::Temporal { name, .. }
            | IrProperty::MeaningfulChoice { name, .. }
            | IrProperty::ReactionCoverage { name, .. }
            | IrProperty::ProbMin { name, .. }
            | IrProperty::ProbMax { name, .. }
            | IrProperty::ChoiceImpact { name, .. }
            | IrProperty::FailsafeCompletable { name, .. }
            | IrProperty::MissableAfter { name, .. }
            | IrProperty::RestSafe { name, .. }
            | IrProperty::DeadlineFeasible { name, .. }
            | IrProperty::CoReachable { name, .. }
            | IrProperty::MutuallyExclusive { name, .. } => {
                any_truncated = true;
                properties.push(PropertyReport {
                    name: name.clone(),
                    kind: "guided_unsupported".into(),
                    verdict: Verdict::BoundedUnknown,
                    detail: "guided A* checks reachability/invariants only; run full BFS, --por, or --symbolic for universal CTL/LTL/deadlock proofs".into(),
                    trace: Vec::new(),
                    cycle: Vec::new(),
                    trace_replayed: true,
                });
            }
        }
    }

    let overall_pass = !any_truncated && properties.iter().all(|p| p.verdict == Verdict::Pass);
    CheckReport {
        states_explored: max_discovered,
        transitions_explored: total_transitions,
        truncated: any_truncated,
        max_states: cfg.max_states,
        assumptions: prog.assumptions.clone(),
        runtime_errors: Vec::new(),
        properties,
        overall_pass,
        unreachable_nodes: Vec::new(),
        unreachable_actions: Vec::new(),
        unreachable_choices: Vec::new(),
        unreachable_match_arms: Vec::new(),
        unreachable_interjections: Vec::new(),
        convergence_audits: Vec::new(),
    }
}
