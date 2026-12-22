//! World-phase threshold cascades, intentional-missable contracts (`missable_after`),
//! cosmetic-only phase boundary detection, and unannotated accidental-lockout auditing (Issue #26).
//!
//! Enforces Hard-Core Invariants:
//! - **I-Phase1:** Zero model-runtime drift — phases lower to standard `IrEnum`/`IrVar` + metadata.
//! - **I-Phase2:** Exact `missable_after` CTL semantics (`EF (!C && T)`,
//!   `AG ((!C && !unless && !done) => EF T)`, and closure check `AG (C => !T)`) shared identically
//!   across explicit BFS and `--symbolic` ROBBD with independently replayed counterexamples and
//!   fail-closed `BoundedUnknown` on truncation.
//! - **I-Phase3:** A phase boundary is marked `cosmetic_only == true` iff `!truncated`, both
//!   adjacent bands are reachable, and 0 NavMap edges, regions, dialogue/ambient nodes, and actor
//!   states differ across the boundary.

use crate::bdd::{SymbolicConfig, check_program_symbolic_core};
use crate::shared::ambient_node_matches_state;
use crate::{
    CheckOptions, NavCache, PropertyReport, StateGraph, TraceStep, Verdict, bounded_unknown,
    check_ctl,
};
use jaquay_ir::{
    CompiledProgram, IrExpr, IrPhase, IrProperty, TransitionLabel, Value, current_region,
    open_nav_adjacency,
};
use jaquay_lang::BinaryOp;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub use crate::shared::{MissableCtlFormulas, build_missable_ctl_formulas};
use crate::shared::combine_missable_closure;

/// Checks one `IrProperty::MissableAfter` contract on an explored explicit `StateGraph`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_missable_explicit(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    after: &IrExpr,
    target: &IrExpr,
    already_satisfied: &IrExpr,
    unless: Option<&IrExpr>,
    strict_closure: bool,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    if graph.truncated {
        return bounded_unknown(name, "missable_after");
    }
    let formulas = build_missable_ctl_formulas(after, target, already_satisfied, unless);

    // 1. Pre-window non-vacuity: target MUST be reachable before `after` holds.
    let pre_rep = check_ctl(
        prog,
        graph,
        name,
        "missable_after",
        &formulas.pre_reachable,
        nav_cache,
    );
    if pre_rep.verdict != Verdict::Pass {
        return PropertyReport {
            name: name.to_string(),
            kind: "missable_after".to_string(),
            verdict: pre_rep.verdict,
            detail: "vacuous missable_after: target is never reachable before the lockout condition holds".into(),
            trace: pre_rep.trace,
            cycle: Vec::new(),
            trace_replayed: pre_rep.trace_replayed,
        };
    }

    // 2. No accidental pre-window lockout before `after`.
    let lock_rep = check_ctl(
        prog,
        graph,
        name,
        "missable_after",
        &formulas.no_pre_lockout,
        nav_cache,
    );
    if lock_rep.verdict != Verdict::Pass {
        return PropertyReport {
            name: name.to_string(),
            kind: "missable_after".to_string(),
            verdict: lock_rep.verdict,
            detail: format!(
                "accidental pre-window lockout: target became permanently unreachable before the declared lockout condition (trace replayed: {})",
                lock_rep.trace_replayed
            ),
            trace: lock_rep.trace,
            cycle: Vec::new(),
            trace_replayed: lock_rep.trace_replayed,
        };
    }

    // 3. Closure receipt after `after`.
    let close_rep = check_ctl(
        prog,
        graph,
        name,
        "missable_after",
        &formulas.cleanly_closed,
        nav_cache,
    );
    combine_missable_closure(name, strict_closure, close_rep)
}



/// Reachability summary for a single phase band.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhaseBandStats {
    pub label: String,
    pub lo: i64,
    pub hi: i64,
    pub reachable_states: usize,
}

/// Exact world mutation delta across an adjacent phase boundary (`from_band -> to_band`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhaseBoundaryDelta {
    pub from_band: String,
    pub to_band: String,
    pub nav_edges_opened: Vec<String>,
    pub nav_edges_closed: Vec<String>,
    pub regions_gained: Vec<String>,
    pub regions_lost: Vec<String>,
    pub nodes_opened: Vec<String>,
    pub nodes_closed: Vec<String>,
    pub actors_changed: Vec<String>,
    /// True iff both bands are reachable and zero spatial edges, regions, dialogue/ambient nodes,
    /// or actor states changed across the boundary (Invariant I-Phase3).
    pub cosmetic_only: bool,
}

/// Per-phase monotonicity and mutation-delta audit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhaseMutationAudit {
    pub var_name: String,
    pub monotonic_declared: bool,
    pub monotonic_pass: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub monotonic_counterexample: Vec<TraceStep>,
    pub monotonic_trace_replayed: bool,
    pub bands: Vec<PhaseBandStats>,
    pub boundaries: Vec<PhaseBoundaryDelta>,
    pub cosmetic_boundaries: Vec<String>,
}

/// Unannotated dialogue node that permanently loses reachability along a non-ending pre-visit path.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnannotatedLockout {
    pub node: String,
    pub detail: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub counterexample: Vec<TraceStep>,
    pub trace_replayed: bool,
}

/// Complete report for `jaquay check --audit-phases`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PhaseAuditReport {
    pub symbolic: bool,
    pub states_explored: usize,
    pub truncated: bool,
    pub overall_pass: bool,
    pub phase_mutations: Vec<PhaseMutationAudit>,
    pub missable_contracts: Vec<PropertyReport>,
    pub unannotated_lockouts: Vec<UnannotatedLockout>,
    pub cosmetic_boundaries: Vec<String>,
}

fn phase_value_i64(val: Value) -> Option<i64> {
    match val {
        Value::Int(n) => Some(n),
        Value::Enum(e) => Some(e as i64),
        _ => None,
    }
}

fn phase_band_index(phase: &IrPhase, val: Value) -> Option<usize> {
    let v = phase_value_i64(val)?;
    phase.bands.iter().position(|b| v >= b.lo && v <= b.hi)
}

#[derive(Default)]
struct BandSnapshot {
    states: usize,
    nav_edges: BTreeSet<(u16, u16)>,
    regions: BTreeSet<u16>,
    nodes: BTreeSet<u16>,
    /// Per-actor set of observed `(status, loc_opt)` tuples in this band.
    actor_states: BTreeMap<u16, BTreeSet<(Value, Option<Value>)>>,
}

/// Computes exact per-phase monotonicity & boundary mutation deltas over an already-explored
/// non-truncated `StateGraph` (shared by `audit_phases_explicit` and `jaquay blindspots`).
pub fn compute_phase_mutations_on_graph(
    prog: &CompiledProgram,
    graph: &StateGraph,
) -> Vec<PhaseMutationAudit> {
    if prog.phases.is_empty() || graph.truncated {
        return Vec::new();
    }
    let n = graph.states.len();

    // Precompute per-state open nav edges, region, enterable/ambient nodes, and actor snapshots.
    let mut state_nav: Vec<Vec<(u16, u16)>> = Vec::with_capacity(n);
    let mut state_regions: Vec<Option<u16>> = Vec::with_capacity(n);
    let mut state_nodes: Vec<Vec<u16>> = Vec::with_capacity(n);

    for (sid, st) in graph.states.iter().enumerate() {
        let mut edges_open = Vec::new();
        if !prog.nav_edges.is_empty()
            && let Ok(adj) = open_nav_adjacency(prog, st)
        {
            for (u, row) in adj.iter().enumerate() {
                for v in row.iter_ones() {
                    edges_open.push((u as u16, v as u16));
                }
            }
        }
        state_nav.push(edges_open);
        state_regions.push(current_region(prog, st));

        let mut avail_nodes = Vec::new();
        for (lbl, _) in &graph.edges[sid] {
            if let TransitionLabel::EnterDialogue { node_id, .. } = lbl
                && !avail_nodes.contains(node_id)
            {
                avail_nodes.push(*node_id);
            }
        }
        for node in &prog.nodes {
            if node.ambient && ambient_node_matches_state(prog, node.id, st) {
                avail_nodes.push(node.id);
            }
        }
        state_nodes.push(avail_nodes);
    }

    let mut out = Vec::with_capacity(prog.phases.len());
    for phase in &prog.phases {
        let num_bands = phase.bands.len();
        let mut snaps: Vec<BandSnapshot> = (0..num_bands).map(|_| BandSnapshot::default()).collect();
        let mut state_band: Vec<Option<usize>> = Vec::with_capacity(n);

        for (sid, st) in graph.states.iter().enumerate() {
            let b_opt = phase_band_index(phase, st.vars[phase.var_id as usize]);
            state_band.push(b_opt);
            if let Some(bi) = b_opt {
                let snap = &mut snaps[bi];
                snap.states += 1;
                for &e in &state_nav[sid] {
                    snap.nav_edges.insert(e);
                }
                if let Some(r) = state_regions[sid] {
                    snap.regions.insert(r);
                }
                for &nid in &state_nodes[sid] {
                    snap.nodes.insert(nid);
                }
                for actor in &prog.actors {
                    let s_val = st.vars[actor.status_var_id as usize];
                    let l_val = actor.loc_var_id.map(|lv| st.vars[lv as usize]);
                    snap.actor_states
                        .entry(actor.id)
                        .or_default()
                        .insert((s_val, l_val));
                }
            }
        }

        // Check monotonicity across every transition (band(next) >= band(curr))
        let mut monotonic_pass = true;
        let mut monotonic_ce = Vec::new();
        let mut monotonic_replayed = false;
        if phase.monotonic {
            'mono: for sid in 0..n {
                let Some(b_cur) = state_band[sid] else {
                    continue;
                };
                for (lbl, next_id) in &graph.edges[sid] {
                    let Some(b_nxt) = state_band[*next_id] else {
                        continue;
                    };
                    if b_nxt < b_cur {
                        monotonic_pass = false;
                        let (root_sid, mut labels) = graph.trace_root_and_labels_concrete(prog, sid);
                        labels.push(lbl.clone());
                        let (trace, replayed) = graph.format_and_verify_trace_from(
                            prog,
                            &graph.states[root_sid],
                            &labels,
                            false,
                        );
                        monotonic_ce = trace;
                        monotonic_replayed = replayed;
                        break 'mono;
                    }
                }
            }
        }

        let bands: Vec<PhaseBandStats> = phase
            .bands
            .iter()
            .enumerate()
            .map(|(i, b)| PhaseBandStats {
                label: b.label.clone(),
                lo: b.lo,
                hi: b.hi,
                reachable_states: snaps[i].states,
            })
            .collect();

        let mut boundaries = Vec::new();
        let mut cosmetic_boundaries = Vec::new();
        for i in 1..num_bands {
            let prev = &snaps[i - 1];
            let curr = &snaps[i];
            if prev.states == 0 || curr.states == 0 {
                continue;
            }
            let fmt_edge = |(u, v): (u16, u16)| {
                format!("{} -> {}", prog.regions[u as usize], prog.regions[v as usize])
            };
            let nav_edges_opened: Vec<String> = curr
                .nav_edges
                .difference(&prev.nav_edges)
                .copied()
                .map(fmt_edge)
                .collect();
            let nav_edges_closed: Vec<String> = prev
                .nav_edges
                .difference(&curr.nav_edges)
                .copied()
                .map(fmt_edge)
                .collect();
            let regions_gained: Vec<String> = curr
                .regions
                .difference(&prev.regions)
                .map(|&r| prog.regions[r as usize].clone())
                .collect();
            let regions_lost: Vec<String> = prev
                .regions
                .difference(&curr.regions)
                .map(|&r| prog.regions[r as usize].clone())
                .collect();
            let nodes_opened: Vec<String> = curr
                .nodes
                .difference(&prev.nodes)
                .map(|&nid| prog.nodes[nid as usize].title.clone())
                .collect();
            let nodes_closed: Vec<String> = prev
                .nodes
                .difference(&curr.nodes)
                .map(|&nid| prog.nodes[nid as usize].title.clone())
                .collect();
            let mut actors_changed = Vec::new();
            for actor in &prog.actors {
                let p_set = prev.actor_states.get(&actor.id);
                let c_set = curr.actor_states.get(&actor.id);
                if p_set != c_set {
                    actors_changed.push(actor.name.clone());
                }
            }
            let cosmetic_only = nav_edges_opened.is_empty()
                && nav_edges_closed.is_empty()
                && regions_gained.is_empty()
                && regions_lost.is_empty()
                && nodes_opened.is_empty()
                && nodes_closed.is_empty()
                && actors_changed.is_empty();
            let from_band = phase.bands[i - 1].label.clone();
            let to_band = phase.bands[i].label.clone();
            if cosmetic_only {
                cosmetic_boundaries.push(format!("{}: {} -> {}", phase.var_name, from_band, to_band));
            }
            boundaries.push(PhaseBoundaryDelta {
                from_band,
                to_band,
                nav_edges_opened,
                nav_edges_closed,
                regions_gained,
                regions_lost,
                nodes_opened,
                nodes_closed,
                actors_changed,
                cosmetic_only,
            });
        }

        out.push(PhaseMutationAudit {
            var_name: phase.var_name.clone(),
            monotonic_declared: phase.monotonic,
            monotonic_pass,
            monotonic_counterexample: monotonic_ce,
            monotonic_trace_replayed: monotonic_replayed,
            bands,
            boundaries,
            cosmetic_boundaries,
        });
    }
    out
}

/// Finds unannotated non-ambient dialogue nodes that are initially reachable (`EF enter(N)`)
/// yet can permanently lose reachability along a non-ending path without ever being entered.
fn detect_unannotated_lockouts(
    prog: &CompiledProgram,
    graph: &StateGraph,
) -> Vec<UnannotatedLockout> {
    if graph.truncated {
        return Vec::new();
    }
    let annotated_nodes: BTreeSet<u16> = prog
        .properties
        .iter()
        .filter_map(|p| match p {
            IrProperty::MissableAfter { target_node, .. } => *target_node,
            _ => None,
        })
        .collect();

    let n = graph.states.len();
    let mut lockouts = Vec::new();

    for node in &prog.nodes {
        if node.ambient || node.location.is_none() || annotated_nodes.contains(&node.id) {
            continue;
        }
        let nid = node.id;

        // 1. Backward BFS from states where `EnterDialogue { node_id == nid }` is enabled.
        let mut can_enter = vec![false; n];
        let mut bq = VecDeque::new();
        for (sid, edges) in graph.edges.iter().enumerate() {
            let has_enter = edges.iter().any(|(lbl, _)| {
                matches!(lbl, TransitionLabel::EnterDialogue { node_id, .. } if *node_id == nid)
            });
            if has_enter {
                can_enter[sid] = true;
                bq.push_back(sid);
            }
        }
        if bq.is_empty() {
            // Node is completely unreachable from start (already reported by dead-node diagnostics).
            continue;
        }
        while let Some(s) = bq.pop_front() {
            for &p in &graph.preds[s] {
                if !can_enter[p] {
                    can_enter[p] = true;
                    bq.push_back(p);
                }
            }
        }

        // 2. Forward BFS from initial roots WITHOUT traversing `EnterDialogue { node_id == nid }`
        //    so we track states reachable without having visited `nid`, plus parent pointers for a
        //    minimal pre-visit lockout trace!
        let mut unvisited_seen = vec![false; n];
        let mut parent: Vec<Option<(usize, TransitionLabel)>> = vec![None; n];
        let mut root_of: Vec<usize> = vec![0; n];
        let mut fq = VecDeque::new();
        for r in 0..graph.num_roots {
            unvisited_seen[r] = true;
            root_of[r] = r;
            fq.push_back(r);
        }
        let mut lockout_sid: Option<usize> = None;
        while let Some(s) = fq.pop_front() {
            // Non-terminal state (`!edges[s].is_empty()`) where `nid` was never visited and can
            // never be entered again -> unannotated accidental lockout!
            if !graph.edges[s].is_empty() && !can_enter[s] {
                lockout_sid = Some(s);
                break;
            }
            for (lbl, nxt) in &graph.edges[s] {
                let nxt = *nxt;
                if matches!(lbl, TransitionLabel::EnterDialogue { node_id, .. } if *node_id == nid) {
                    continue;
                }
                if !unvisited_seen[nxt] {
                    unvisited_seen[nxt] = true;
                    parent[nxt] = Some((s, lbl.clone()));
                    root_of[nxt] = root_of[s];
                    fq.push_back(nxt);
                }
            }
        }

        if let Some(bad_sid) = lockout_sid {
            let mut labels = Vec::new();
            let mut cur = bad_sid;
            while let Some((prev, lbl)) = &parent[cur] {
                labels.push(lbl.clone());
                cur = *prev;
            }
            labels.reverse();
            let root_sid = root_of[bad_sid];
            let (trace, replayed) = graph.format_and_verify_trace_from(
                prog,
                &graph.states[root_sid],
                &labels,
                false,
            );
            lockouts.push(UnannotatedLockout {
                node: node.title.clone(),
                detail: format!(
                    "unannotated dialogue node '{}' permanently loses reachability along a non-ending path without being visited; fix the lockout or declare `missable_after(<cond>) {};`",
                    node.title, node.title
                ),
                counterexample: trace,
                trace_replayed: replayed,
            });
        }
    }

    lockouts
}

/// Runs the full `--audit-phases` report in explicit BFS mode.
pub fn audit_phases_explicit(prog: &CompiledProgram, opts: CheckOptions) -> PhaseAuditReport {
    let exact_opts = CheckOptions {
        max_states: opts.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), exact_opts);
    let n = graph.states.len();
    let mut nav_cache = NavCache::new(n, prog.regions.len());

    let mut missable_contracts = Vec::new();
    for prop in &prog.properties {
        if let IrProperty::MissableAfter {
            name,
            after,
            target,
            already_satisfied,
            unless,
            strict_closure,
            ..
        } = prop
        {
            missable_contracts.push(check_missable_explicit(
                prog,
                &graph,
                name,
                after,
                target,
                already_satisfied,
                unless.as_ref(),
                *strict_closure,
                &mut nav_cache,
            ));
        }
    }

    if graph.truncated {
        return PhaseAuditReport {
            symbolic: false,
            states_explored: n,
            truncated: true,
            overall_pass: false,
            phase_mutations: Vec::new(),
            missable_contracts,
            unannotated_lockouts: Vec::new(),
            cosmetic_boundaries: Vec::new(),
        };
    }

    let phase_mutations = compute_phase_mutations_on_graph(prog, &graph);
    let unannotated_lockouts = detect_unannotated_lockouts(prog, &graph);
    let cosmetic_boundaries: Vec<String> = phase_mutations
        .iter()
        .flat_map(|p| p.cosmetic_boundaries.iter().cloned())
        .collect();

    let overall_pass = phase_mutations.iter().all(|p| p.monotonic_pass)
        && missable_contracts.iter().all(|m| m.verdict == Verdict::Pass)
        && unannotated_lockouts.is_empty();

    PhaseAuditReport {
        symbolic: false,
        states_explored: n,
        truncated: false,
        overall_pass,
        phase_mutations,
        missable_contracts,
        unannotated_lockouts,
        cosmetic_boundaries,
    }
}

/// Runs the `--audit-phases` report with symbolic ROBBD verification for `missable_after`
/// contracts and phase monotonicity, plus explicit per-boundary delta & unannotated-lockout
/// inspection (failing closed if explicit exploration truncates).
pub fn audit_phases_symbolic(
    prog: &CompiledProgram,
    sym_cfg: SymbolicConfig,
    explicit_opts: CheckOptions,
) -> PhaseAuditReport {
    // 1. Verify all `missable_after` + synthetic monotonicity `transition_invariant`s in ROBBD.
    let mut sym_prog = prog.clone();
    sym_prog.properties.retain(|p| matches!(p, IrProperty::MissableAfter { .. }));
    let mut mono_prop_names = Vec::new();
    for phase in &prog.phases {
        if phase.monotonic {
            let pname = format!("__phase_monotonic_{}", phase.var_name);
            mono_prop_names.push((phase.var_name.clone(), pname.clone()));
            sym_prog.properties.push(IrProperty::TransitionInvariant {
                name: pname,
                expr: IrExpr::Binary(
                    BinaryOp::Ge,
                    Box::new(IrExpr::PrimedVar(phase.var_id)),
                    Box::new(IrExpr::Var(phase.var_id)),
                ),
            });
        }
    }

    let sym_res = check_program_symbolic_core(&sym_prog, sym_cfg);
    let (mut missable_contracts, sym_mono_map, sym_states, sym_truncated) = match sym_res {
        Ok(rep) => {
            let mut miss = Vec::new();
            let mut mono_map: BTreeMap<String, PropertyReport> = BTreeMap::new();
            for p in rep.properties {
                if p.kind == "missable_after" {
                    miss.push(p);
                } else {
                    mono_map.insert(p.name.clone(), p);
                }
            }
            let st = rep
                .reachable_states_exact
                .map(|v| v.min(usize::MAX as u128) as usize)
                .unwrap_or_else(|| rep.reachable_states_approx.min(usize::MAX as f64) as usize);
            (miss, mono_map, st, false)
        }
        Err(e) => {
            let miss: Vec<PropertyReport> = prog
                .properties
                .iter()
                .filter_map(|p| match p {
                    IrProperty::MissableAfter { name, .. } => Some(PropertyReport {
                        name: name.clone(),
                        kind: "missable_after".into(),
                        verdict: Verdict::BoundedUnknown,
                        detail: format!("symbolic ROBBD phase audit failed closed: {e}"),
                        trace: Vec::new(),
                        cycle: Vec::new(),
                        trace_replayed: false,
                    }),
                    _ => None,
                })
                .collect();
            (miss, BTreeMap::new(), 0, true)
        }
    };

    // 2. Also run explicit delta & unannotated-lockout audit (exact if under max_states).
    let exp = audit_phases_explicit(prog, explicit_opts);
    if missable_contracts.is_empty() && !exp.missable_contracts.is_empty() {
        missable_contracts = exp.missable_contracts;
    }

    let mut phase_mutations = exp.phase_mutations;
    // Overlay symbolic monotonicity verdicts onto phase_mutations (or synthesize if explicit truncated).
    if !sym_truncated && !exp.truncated {
        for pm in &mut phase_mutations {
            if let Some((_, pname)) = mono_prop_names.iter().find(|(v, _)| v == &pm.var_name)
                && let Some(mrep) = sym_mono_map.get(pname)
            {
                pm.monotonic_pass = mrep.verdict == Verdict::Pass;
                if !pm.monotonic_pass && pm.monotonic_counterexample.is_empty() {
                    pm.monotonic_counterexample = mrep.trace.clone();
                    pm.monotonic_trace_replayed = mrep.trace_replayed;
                }
            }
        }
    }

    let truncated = sym_truncated || exp.truncated;
    let cosmetic_boundaries: Vec<String> = phase_mutations
        .iter()
        .flat_map(|p| p.cosmetic_boundaries.iter().cloned())
        .collect();
    let overall_pass = !truncated
        && phase_mutations.iter().all(|p| p.monotonic_pass)
        && missable_contracts.iter().all(|m| m.verdict == Verdict::Pass)
        && exp.unannotated_lockouts.is_empty();

    PhaseAuditReport {
        symbolic: true,
        states_explored: sym_states.max(exp.states_explored),
        truncated,
        overall_pass,
        phase_mutations,
        missable_contracts,
        unannotated_lockouts: exp.unannotated_lockouts,
        cosmetic_boundaries,
    }
}
