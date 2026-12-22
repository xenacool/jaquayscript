//! Cyclic time-of-day clock verification, rest/exhaustion anti-starvation (`rest_safe`),
//! hard-deadline feasibility (`deadline_feasible`), deadline-slack computation, and impossible
//! schedule-collision detection (`jaquay check --audit-clocks`, Issue #32).

use crate::{
    CheckOptions, NavCache, PropertyReport, StateGraph, SymbolicConfig, TraceStep, Verdict,
    check_program_symbolic, ctl, eval_expr_on_cached,
};
use jaquay_ir::{
    BitSet256, CompiledProgram, EvalCtx, IrClock, IrCtlFormula, IrExpr, IrProperty,
    TransitionLabel, Value, eval_bool_with_nav, expr_uses_nav, open_nav_adjacency,
    replay_trace_from,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClockSummary {
    pub name: String,
    pub min_day: i64,
    pub max_day: i64,
    pub slots_per_day: i64,
    pub total_playable_slots: i64,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fatigue_limit: Option<i64>,
    pub reachable_day_slots: usize,
    pub total_day_slots: usize,
    pub deadline_reachable: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_reachable_fatigue: Option<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub exhaustion_reachable: Option<bool>,
    pub day_rollovers_reached: Vec<(i64, i64)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeadlineSlackEntry {
    pub name: String,
    pub kind: String,
    pub clock_name: String,
    pub verdict: Verdict,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub earliest_elapsed_slot: Option<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub deadline_slack_slots: Option<i64>,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScheduleCollision {
    pub kind: String,
    pub name: String,
    pub clock_vars_referenced: Vec<String>,
    pub verdict: Verdict,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ClockAuditReport {
    pub backend: String,
    pub states_explored: u128,
    pub truncated: bool,
    pub clocks: Vec<ClockSummary>,
    pub rest_safe_properties: Vec<PropertyReport>,
    pub deadline_properties: Vec<PropertyReport>,
    pub deadline_slacks: Vec<DeadlineSlackEntry>,
    pub schedule_collisions: Vec<ScheduleCollision>,
    pub overall_pass: bool,
}

pub(crate) fn eval_bool_cached(
    prog: &CompiledProgram,
    graph: &StateGraph,
    sid: usize,
    expr: &IrExpr,
    uses_nav: bool,
    nav_cache: &mut NavCache,
) -> bool {
    eval_expr_on_cached(prog, &graph.states[sid], sid, expr, uses_nav, nav_cache)
}

fn clock_elapsed_in_state(clk: &IrClock, st: &jaquay_ir::WorldState) -> Option<i64> {
    let day = match st.vars[clk.day_var_id as usize] {
        Value::Int(d) => d,
        _ => return None,
    };
    let slot = match st.vars[clk.slot_var_id as usize] {
        Value::Int(s) => s,
        _ => return None,
    };
    Some((day - clk.min_day) * clk.slots_per_day + slot)
}

pub(crate) fn reconstruct_verified_trace(
    prog: &CompiledProgram,
    graph: &StateGraph,
    target_sid: usize,
) -> (Vec<TraceStep>, bool) {
    let mut rev: Vec<(usize, TransitionLabel)> = Vec::new();
    let mut cur = target_sid;
    while let Some((pid, lbl)) = &graph.parent[cur] {
        rev.push((cur, lbl.clone()));
        cur = *pid;
    }
    rev.reverse();
    let root_state = &graph.states[cur];
    let labels: Vec<TransitionLabel> = rev.iter().map(|(_, l)| l.clone()).collect();
    let replayed = replay_trace_from(prog, root_state, &labels)
        .is_ok_and(|(final_st, viol)| viol.is_none() && final_st == graph.states[target_sid]);
    let mut steps = vec![TraceStep {
        action: "<init>".into(),
        state_summary: prog.format_state(root_state),
    }];
    for (sid, lbl) in rev {
        steps.push(TraceStep {
            action: prog.format_label(&lbl),
            state_summary: prog.format_state(&graph.states[sid]),
        });
    }
    (steps, replayed)
}

pub(crate) fn depth_from_root(graph: &StateGraph, mut sid: usize) -> usize {
    let mut d = 0usize;
    while let Some((pid, _)) = graph.parent[sid] {
        d += 1;
        sid = pid;
    }
    d
}

/// Checks one `IrProperty::RestSafe` property on an explored explicit `StateGraph`.
pub(crate) fn check_rest_safe_explicit(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    clock_id: u16,
    formula: &IrCtlFormula,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    let clk = &prog.clocks[clock_id as usize];
    // `formula` has outer shape `AG(inner)` where `inner = P => E[Q U R]`.
    let inner = match formula {
        IrCtlFormula::AG(f) => f.as_ref(),
        other => other,
    };
    let sat = ctl::eval_ctl_set(prog, graph, inner, nav_cache);
    let failing_sid = (0..graph.states.len())
        .filter(|&s| !sat[s])
        .min_by_key(|&s| depth_from_root(graph, s));

    if let Some(bad_sid) = failing_sid {
        if graph.truncated {
            return PropertyReport {
                name: name.into(),
                kind: "rest_safe".into(),
                verdict: Verdict::BoundedUnknown,
                detail: format!(
                    "exploration truncated at {} states before confirming whether recovery is reachable from state #{bad_sid}",
                    graph.states.len()
                ),
                trace: Vec::new(),
                cycle: Vec::new(),
                trace_replayed: false,
            };
        }
        let (trace, replayed) = reconstruct_verified_trace(prog, graph, bad_sid);
        let st = &graph.states[bad_sid];
        let day = st.vars[clk.day_var_id as usize];
        let slot = st.vars[clk.slot_var_id as usize];
        let fat = clk
            .fatigue_var_id
            .map(|fid| format!(", fatigue={:?}", st.vars[fid as usize]))
            .unwrap_or_default();
        return PropertyReport {
            name: name.into(),
            kind: "rest_safe".into(),
            verdict: Verdict::Fail,
            detail: format!(
                "REST/EXHAUSTION SOFTLOCK on clock '{}' at state #{bad_sid} (day={day:?}, slot={slot:?}{fat}) — no recovery path exists before fatal exhaustion or deadline!",
                clk.name
            ),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        };
    }

    if graph.truncated {
        return PropertyReport {
            name: name.into(),
            kind: "rest_safe".into(),
            verdict: Verdict::BoundedUnknown,
            detail: format!(
                "held across {} explored states, but exploration truncated before exhausting clock '{}'",
                graph.states.len(),
                clk.name
            ),
            trace: Vec::new(),
            cycle: Vec::new(),
            trace_replayed: false,
        };
    }

    PropertyReport {
        name: name.into(),
        kind: "rest_safe".into(),
        verdict: Verdict::Pass,
        detail: format!(
            "verified anti-starvation on clock '{}' across all {} reachable states",
            clk.name,
            graph.states.len()
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

/// Checks one `IrProperty::DeadlineFeasible` property on an explored explicit `StateGraph`.
pub(crate) fn check_deadline_feasible_explicit(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    clock_id: u16,
    before_deadline_target: &IrExpr,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    let clk = &prog.clocks[clock_id as usize];
    let uses_nav = expr_uses_nav(before_deadline_target);
    let mut best: Option<(i64, usize, usize)> = None; // (elapsed_slot, depth, sid)
    for sid in 0..graph.states.len() {
        if eval_bool_cached(prog, graph, sid, before_deadline_target, uses_nav, nav_cache) {
            let elapsed = clock_elapsed_in_state(clk, &graph.states[sid]).unwrap_or(i64::MAX);
            let depth = depth_from_root(graph, sid);
            if best.is_none_or(|(be, bd, _)| (elapsed, depth) < (be, bd)) {
                best = Some((elapsed, depth, sid));
            }
        }
    }

    if let Some((earliest, _, sid)) = best {
        let last_playable = (clk.max_day - clk.min_day + 1) * clk.slots_per_day - 1;
        let slack = (last_playable - earliest).max(0);
        let (trace, replayed) = reconstruct_verified_trace(prog, graph, sid);
        return PropertyReport {
            name: name.into(),
            kind: "deadline_feasible".into(),
            verdict: Verdict::Pass,
            detail: format!(
                "reachable before clock '{}' deadline at elapsed slot {earliest} (slack: {slack} slot(s) remaining)",
                clk.name
            ),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        };
    }

    if graph.truncated {
        return PropertyReport {
            name: name.into(),
            kind: "deadline_feasible".into(),
            verdict: Verdict::BoundedUnknown,
            detail: format!(
                "exploration truncated at {} states before finding target before clock '{}' deadline",
                graph.states.len(),
                clk.name
            ),
            trace: Vec::new(),
            cycle: Vec::new(),
            trace_replayed: false,
        };
    }

    PropertyReport {
        name: name.into(),
        kind: "deadline_feasible".into(),
        verdict: Verdict::Fail,
        detail: format!(
            "target is NEVER reachable before clock '{}' hard deadline (day {}..{}, {} slots/day)",
            clk.name, clk.min_day, clk.max_day, clk.slots_per_day
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: false,
    }
}

fn summarize_clocks_on_graph(prog: &CompiledProgram, graph: &StateGraph) -> Vec<ClockSummary> {
    let mut out = Vec::with_capacity(prog.clocks.len());
    for clk in &prog.clocks {
        let mut day_slots: BTreeSet<(i64, i64)> = BTreeSet::new();
        let mut deadline_reachable = false;
        let mut max_fatigue: Option<i64> = clk.fatigue_var_id.map(|_| 0);
        let mut exhaustion_reachable: Option<bool> = clk.fatigue_limit.map(|_| false);
        let mut rollovers: BTreeSet<(i64, i64)> = BTreeSet::new();

        for (sid, st) in graph.states.iter().enumerate() {
            if let (Value::Int(d), Value::Int(s)) = (
                st.vars[clk.day_var_id as usize],
                st.vars[clk.slot_var_id as usize],
            ) {
                if d > clk.max_day {
                    deadline_reachable = true;
                } else {
                    day_slots.insert((d, s));
                }
                for &(_, nxt) in &graph.edges[sid] {
                    if let Value::Int(nd) = graph.states[nxt].vars[clk.day_var_id as usize]
                        && nd > d
                    {
                        rollovers.insert((d, nd));
                    }
                }
            }
            if let Some(fvid) = clk.fatigue_var_id
                && let Value::Int(f) = st.vars[fvid as usize]
            {
                max_fatigue = Some(max_fatigue.unwrap_or(0).max(f));
                if let Some(lim) = clk.fatigue_limit
                    && f >= lim
                {
                    exhaustion_reachable = Some(true);
                }
            }
        }
        let total_playable_slots = (clk.max_day - clk.min_day + 1) * clk.slots_per_day;
        out.push(ClockSummary {
            name: clk.name.clone(),
            min_day: clk.min_day,
            max_day: clk.max_day,
            slots_per_day: clk.slots_per_day,
            total_playable_slots,
            fatigue_limit: clk.fatigue_limit,
            reachable_day_slots: day_slots.len(),
            total_day_slots: total_playable_slots.max(0) as usize,
            deadline_reachable,
            max_reachable_fatigue: max_fatigue,
            exhaustion_reachable,
            day_rollovers_reached: rollovers.into_iter().collect(),
        });
    }
    out
}

fn clock_time_var_mask(prog: &CompiledProgram) -> BitSet256 {
    let mut mask = BitSet256::EMPTY;
    for clk in &prog.clocks {
        mask.set(clk.day_var_id as u32);
        mask.set(clk.slot_var_id as u32);
    }
    mask
}

fn detect_schedule_collisions_on_graph(
    prog: &CompiledProgram,
    graph: &StateGraph,
    nodes_visited: BitSet256,
) -> Vec<ScheduleCollision> {
    if prog.clocks.is_empty() {
        return Vec::new();
    }
    let time_mask = clock_time_var_mask(prog);
    let mut fired_actions: BTreeSet<u16> = BTreeSet::new();
    let mut entered_nodes: BTreeSet<u16> = BTreeSet::new();
    for nid in nodes_visited.iter_ones() {
        entered_nodes.insert(nid as u16);
    }
    for edges in &graph.edges {
        for (lbl, _) in edges {
            match lbl {
                TransitionLabel::Action { action_id, .. } => {
                    fired_actions.insert(*action_id);
                }
                TransitionLabel::EnterDialogue { node_id, .. } => {
                    entered_nodes.insert(*node_id);
                }
                _ => {}
            }
        }
    }
    // Also check ambient nodes enterability against reachable non-dialogue states.
    for node in &prog.nodes {
        if !node.ambient || node.location.is_none() {
            continue;
        }
        let loc_r = node.location.unwrap();
        let req_expr = node.requires_expr();
        let req_uses_nav = req_expr.as_ref().is_some_and(expr_uses_nav);
        for st in &graph.states {
            if st.dialogue.is_some() || jaquay_ir::current_region(prog, st) != Some(loc_r) {
                continue;
            }
            let ok = match &req_expr {
                None => true,
                Some(e) => {
                    let nav = if req_uses_nav {
                        open_nav_adjacency(prog, st).ok()
                    } else {
                        None
                    };
                    eval_bool_with_nav(e, EvalCtx::new(prog, st), nav.as_deref()).unwrap_or(false)
                }
            };
            if ok {
                entered_nodes.insert(node.id);
                break;
            }
        }
    }

    let mut collisions = Vec::new();
    // 1. Time-windowed location-bound dialogue nodes never reachable
    for node in &prog.nodes {
        if node.location.is_none() || entered_nodes.contains(&node.id) {
            continue;
        }
        let mut reads = BitSet256::EMPTY;
        for req in &node.requires {
            reads = reads.union(req.expr.read_var_mask());
        }
        let clk_reads = reads.intersect(time_mask);
        if clk_reads.is_empty() {
            continue;
        }
        let var_names: Vec<String> = clk_reads
            .iter_ones()
            .map(|vid| prog.vars[vid as usize].name.clone())
            .collect();
        let verdict = if graph.truncated {
            Verdict::BoundedUnknown
        } else {
            Verdict::Fail
        };
        collisions.push(ScheduleCollision {
            kind: "dialogue_node".into(),
            name: node.title.clone(),
            clock_vars_referenced: var_names.clone(),
            verdict,
            detail: if graph.truncated {
                format!(
                    "time-windowed dialogue '{}' (reads {}) not reached within truncation cap",
                    node.title,
                    var_names.join(", ")
                )
            } else {
                format!(
                    "IMPOSSIBLE SCHEDULE COLLISION: time-windowed dialogue '{}' (reads {}) is unreachable across all {} states",
                    node.title,
                    var_names.join(", "),
                    graph.states.len()
                )
            },
        });
    }

    // 2. Time-windowed actions never reachable
    for act in &prog.actions {
        if fired_actions.contains(&act.id) {
            continue;
        }
        let mut reads = BitSet256::EMPTY;
        for req in &act.requires {
            reads = reads.union(req.expr.read_var_mask());
        }
        let clk_reads = reads.intersect(time_mask);
        if clk_reads.is_empty() {
            continue;
        }
        let var_names: Vec<String> = clk_reads
            .iter_ones()
            .map(|vid| prog.vars[vid as usize].name.clone())
            .collect();
        let verdict = if graph.truncated {
            Verdict::BoundedUnknown
        } else {
            Verdict::Fail
        };
        collisions.push(ScheduleCollision {
            kind: "action".into(),
            name: act.name.clone(),
            clock_vars_referenced: var_names.clone(),
            verdict,
            detail: if graph.truncated {
                format!(
                    "time-windowed action '{}' (reads {}) not reached within truncation cap",
                    act.name,
                    var_names.join(", ")
                )
            } else {
                format!(
                    "IMPOSSIBLE SCHEDULE COLLISION: time-windowed action '{}' (reads {}) is unreachable across all {} states",
                    act.name,
                    var_names.join(", "),
                    graph.states.len()
                )
            },
        });
    }

    collisions
}

fn compute_deadline_slacks_on_graph(
    prog: &CompiledProgram,
    graph: &StateGraph,
    nav_cache: &mut NavCache,
) -> Vec<DeadlineSlackEntry> {
    let mut entries = Vec::new();
    for prop in &prog.properties {
        match prop {
            IrProperty::DeadlineFeasible {
                name,
                clock_id,
                before_deadline_target,
                ..
            } => {
                let clk = &prog.clocks[*clock_id as usize];
                let uses_nav = expr_uses_nav(before_deadline_target);
                let mut earliest: Option<i64> = None;
                for sid in 0..graph.states.len() {
                    if eval_bool_cached(
                        prog,
                        graph,
                        sid,
                        before_deadline_target,
                        uses_nav,
                        nav_cache,
                    ) && let Some(el) = clock_elapsed_in_state(clk, &graph.states[sid])
                    {
                        earliest = Some(earliest.map_or(el, |p| p.min(el)));
                    }
                }
                let last_playable = (clk.max_day - clk.min_day + 1) * clk.slots_per_day - 1;
                let (verdict, slack, detail) = match earliest {
                    Some(el) => {
                        let sl = (last_playable - el).max(0);
                        (
                            Verdict::Pass,
                            Some(sl),
                            format!("reachable at elapsed slot {el} (slack {sl} slot(s))"),
                        )
                    }
                    None if graph.truncated => (
                        Verdict::BoundedUnknown,
                        None,
                        "truncated before reaching target".into(),
                    ),
                    None => (
                        Verdict::Fail,
                        None,
                        format!("unreachable before clock '{}' deadline", clk.name),
                    ),
                };
                entries.push(DeadlineSlackEntry {
                    name: name.clone(),
                    kind: "deadline_feasible".into(),
                    clock_name: clk.name.clone(),
                    verdict,
                    earliest_elapsed_slot: earliest,
                    deadline_slack_slots: slack,
                    detail,
                });
            }
            IrProperty::NoSoftlock { name, formula } if !prog.clocks.is_empty() => {
                if let Some((goal, _unless)) = crate::shared::extract_no_softlock_goal(formula) {
                    let clk = &prog.clocks[0];
                    let uses_nav = expr_uses_nav(&goal);
                    let mut earliest: Option<i64> = None;
                    for sid in 0..graph.states.len() {
                        let not_passed = match graph.states[sid].vars[clk.day_var_id as usize] {
                            Value::Int(d) => d <= clk.max_day,
                            _ => false,
                        };
                        if not_passed
                            && eval_bool_cached(prog, graph, sid, &goal, uses_nav, nav_cache)
                            && let Some(el) = clock_elapsed_in_state(clk, &graph.states[sid])
                        {
                            earliest = Some(earliest.map_or(el, |p| p.min(el)));
                        }
                    }
                    let last_playable = (clk.max_day - clk.min_day + 1) * clk.slots_per_day - 1;
                    let (verdict, slack, detail) = match earliest {
                        Some(el) => {
                            let sl = (last_playable - el).max(0);
                            (
                                Verdict::Pass,
                                Some(sl),
                                format!("goal reachable at elapsed slot {el} (slack {sl} slot(s))"),
                            )
                        }
                        None if graph.truncated => (
                            Verdict::BoundedUnknown,
                            None,
                            "truncated before reaching goal".into(),
                        ),
                        None => (
                            Verdict::Fail,
                            None,
                            format!("goal unreachable before clock '{}' deadline", clk.name),
                        ),
                    };
                    entries.push(DeadlineSlackEntry {
                        name: name.clone(),
                        kind: "no_softlock_goal".into(),
                        clock_name: clk.name.clone(),
                        verdict,
                        earliest_elapsed_slot: earliest,
                        deadline_slack_slots: slack,
                        detail,
                    });
                }
            }
            _ => {}
        }
    }
    entries
}

/// Runs the explicit-BFS `--audit-clocks` verification report.
pub fn audit_clocks_explicit(prog: &CompiledProgram, opts: CheckOptions) -> ClockAuditReport {
    let (graph, cov) = StateGraph::explore_with_options_inner(
        prog,
        prog.initial_states(),
        CheckOptions {
            max_states: opts.max_states,
            use_por: false,
            use_symmetry: false,
        },
    );
    let mut nav_cache = NavCache::new(graph.states.len(), prog.regions.len());
    let clocks = summarize_clocks_on_graph(prog, &graph);

    let mut rest_safe_properties = Vec::new();
    let mut deadline_properties = Vec::new();
    for prop in &prog.properties {
        match prop {
            IrProperty::RestSafe {
                name,
                clock_id,
                formula,
                ..
            } => {
                rest_safe_properties.push(check_rest_safe_explicit(
                    prog,
                    &graph,
                    name,
                    *clock_id,
                    formula,
                    &mut nav_cache,
                ));
            }
            IrProperty::DeadlineFeasible {
                name,
                clock_id,
                before_deadline_target,
                ..
            } => {
                deadline_properties.push(check_deadline_feasible_explicit(
                    prog,
                    &graph,
                    name,
                    *clock_id,
                    before_deadline_target,
                    &mut nav_cache,
                ));
            }
            _ => {}
        }
    }

    let deadline_slacks = compute_deadline_slacks_on_graph(prog, &graph, &mut nav_cache);
    let schedule_collisions = detect_schedule_collisions_on_graph(prog, &graph, cov.nodes_visited);
    let overall_pass = !graph.truncated
        && rest_safe_properties.iter().all(|p| p.verdict == Verdict::Pass)
        && deadline_properties.iter().all(|p| p.verdict == Verdict::Pass)
        && schedule_collisions.is_empty();

    ClockAuditReport {
        backend: "explicit".into(),
        states_explored: graph.states.len() as u128,
        truncated: graph.truncated,
        clocks,
        rest_safe_properties,
        deadline_properties,
        deadline_slacks,
        schedule_collisions,
        overall_pass,
    }
}

/// Runs `--audit-clocks --symbolic`, using exact ROBBD verification for `rest_safe` and
/// `deadline_feasible` plus explicit slack/coverage/schedule-collision diagnostics.
pub fn audit_clocks_symbolic(
    prog: &CompiledProgram,
    sym_cfg: SymbolicConfig,
    explicit_opts: CheckOptions,
) -> ClockAuditReport {
    let mut sym_prog = prog.clone();
    sym_prog.properties.retain(|p| {
        matches!(
            p,
            IrProperty::RestSafe { .. } | IrProperty::DeadlineFeasible { .. }
        )
    });
    let sym_res = check_program_symbolic(&sym_prog, sym_cfg);
    let (mut rest_props, mut dl_props, sym_states, sym_failed) = match sym_res {
        Ok(rep) => {
            let mut rs = Vec::new();
            let mut dl = Vec::new();
            for p in rep.properties {
                if p.kind == "rest_safe" {
                    rs.push(p);
                } else if p.kind == "deadline_feasible" {
                    dl.push(p);
                }
            }
            let st = rep
                .reachable_states_exact
                .unwrap_or(rep.reachable_states_approx as u128);
            (rs, dl, Some(st), false)
        }
        Err(_) => (Vec::new(), Vec::new(), None, true),
    };

    let explicit = audit_clocks_explicit(prog, explicit_opts);
    if sym_failed {
        rest_props = explicit.rest_safe_properties;
        dl_props = explicit.deadline_properties;
    } else {
        // Ensure exact property order matches source declarations.
        let mut rs_map: BTreeMap<String, PropertyReport> =
            rest_props.into_iter().map(|p| (p.name.clone(), p)).collect();
        let mut dl_map: BTreeMap<String, PropertyReport> =
            dl_props.into_iter().map(|p| (p.name.clone(), p)).collect();
        rest_props = Vec::new();
        dl_props = Vec::new();
        for p in &prog.properties {
            match p {
                IrProperty::RestSafe { name, .. } => {
                    if let Some(r) = rs_map.remove(name) {
                        rest_props.push(r);
                    }
                }
                IrProperty::DeadlineFeasible { name, .. } => {
                    if let Some(r) = dl_map.remove(name) {
                        dl_props.push(r);
                    }
                }
                _ => {}
            }
        }
    }

    let overall_pass = !explicit.truncated
        && !sym_failed
        && rest_props.iter().all(|p| p.verdict == Verdict::Pass)
        && dl_props.iter().all(|p| p.verdict == Verdict::Pass)
        && explicit.schedule_collisions.is_empty();

    ClockAuditReport {
        backend: if sym_failed {
            "explicit-fallback".into()
        } else {
            "symbolic".into()
        },
        states_explored: sym_states.unwrap_or(explicit.states_explored),
        truncated: explicit.truncated,
        clocks: explicit.clocks,
        rest_safe_properties: rest_props,
        deadline_properties: dl_props,
        deadline_slacks: explicit.deadline_slacks,
        schedule_collisions: explicit.schedule_collisions,
        overall_pass,
    }
}
