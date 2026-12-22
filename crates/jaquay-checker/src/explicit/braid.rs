//! Braided convergence & non-illusion-of-choice guardrails (`meaningful_choice`, `reaction_coverage`, Issue #8).

use crate::shared::MatrixEntry;
use crate::{NavCache, PropertyReport, StateGraph, Verdict, eval_expr_on_cached};
use jaquay_ir::{CompiledProgram, EvalCtx, IrExpr, IrType, eval_expr, expr_uses_nav};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Structured convergence audit emitted for `meaningful_choice` and `reaction_coverage` properties.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ConvergenceAudit {
    pub property_name: String,
    pub kind: String,
    pub distinct_outcomes: usize,
    pub outcomes: Vec<MatrixEntry>,
}

fn eval_observable_tuple(
    prog: &CompiledProgram,
    state: &jaquay_ir::WorldState,
    observables: &[(IrExpr, IrType)],
) -> Option<Vec<String>> {
    let mut out = Vec::with_capacity(observables.len());
    let ctx = EvalCtx::new(prog, state);
    for (expr, ty) in observables {
        let val = eval_expr(expr, ctx).ok()?;
        out.push(prog.format_value(ty, val));
    }
    Some(out)
}

fn format_tuple(t: &[String]) -> String {
    if t.len() == 1 {
        t[0].clone()
    } else {
        format!("({})", t.join(", "))
    }
}

fn build_audit_entries(
    prog: &CompiledProgram,
    graph: &StateGraph,
    map: &BTreeMap<Vec<String>, usize>,
) -> Vec<MatrixEntry> {
    let mut out = Vec::with_capacity(map.len());
    for (tuple, &sid) in map {
        let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sid);
        let (trace, replayed) =
            graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
        out.push(MatrixEntry {
            tuple: tuple.clone(),
            trace,
            trace_replayed: replayed,
        });
    }
    out
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_meaningful_choice(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    branch_a: &IrExpr,
    branch_b: &IrExpr,
    convergence: &IrExpr,
    observables: &[(IrExpr, IrType)],
    strict: bool,
    nav_cache: &mut NavCache,
) -> (PropertyReport, ConvergenceAudit) {
    let conv_nav = expr_uses_nav(convergence);
    let a_nav = expr_uses_nav(branch_a);
    let b_nav = expr_uses_nav(branch_b);

    let mut map_a: BTreeMap<Vec<String>, usize> = BTreeMap::new();
    let mut map_b: BTreeMap<Vec<String>, usize> = BTreeMap::new();
    let mut map_all: BTreeMap<Vec<String>, usize> = BTreeMap::new();

    for (sid, st) in graph.states.iter().enumerate() {
        if !eval_expr_on_cached(prog, st, sid, convergence, conv_nav, nav_cache) {
            continue;
        }
        let in_a = eval_expr_on_cached(prog, st, sid, branch_a, a_nav, nav_cache);
        let in_b = eval_expr_on_cached(prog, st, sid, branch_b, b_nav, nav_cache);
        if !in_a && !in_b {
            continue;
        }
        let Some(tuple) = eval_observable_tuple(prog, st, observables) else {
            continue;
        };
        map_all.entry(tuple.clone()).or_insert(sid);
        if in_a {
            map_a.entry(tuple.clone()).or_insert(sid);
        }
        if in_b {
            map_b.entry(tuple).or_insert(sid);
        }
    }

    let outcomes = build_audit_entries(prog, graph, &map_all);
    let audit = ConvergenceAudit {
        property_name: name.to_string(),
        kind: "meaningful_choice".to_string(),
        distinct_outcomes: outcomes.len(),
        outcomes,
    };

    if map_a.is_empty() || map_b.is_empty() {
        let missing = match (map_a.is_empty(), map_b.is_empty()) {
            (true, true) => "neither branch A nor branch B reached the convergence point",
            (true, false) => "branch A never reached the convergence point",
            (false, true) => "branch B never reached the convergence point",
            _ => unreachable!(),
        };
        let verdict = if graph.truncated {
            Verdict::BoundedUnknown
        } else {
            Verdict::Fail
        };
        return (
            PropertyReport {
                name: name.into(),
                kind: "meaningful_choice".into(),
                verdict,
                detail: format!("{missing} across {} explored states", graph.states.len()),
                trace: Vec::new(),
                cycle: Vec::new(),
                trace_replayed: false,
            },
            audit,
        );
    }

    let keys_a: BTreeSet<&Vec<String>> = map_a.keys().collect();
    let keys_b: BTreeSet<&Vec<String>> = map_b.keys().collect();

    if strict {
        if let Some(&overlap) = keys_a.intersection(&keys_b).next() {
            let sid = map_a[overlap];
            let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sid);
            let (trace, replayed) =
                graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
            return (
                PropertyReport {
                    name: name.into(),
                    kind: "meaningful_choice".into(),
                    verdict: Verdict::Fail,
                    detail: format!(
                        "illusion-of-choice overlap: both branches can converge with identical observables {}",
                        format_tuple(overlap)
                    ),
                    trace,
                    cycle: Vec::new(),
                    trace_replayed: replayed,
                },
                audit,
            );
        }
        if graph.truncated {
            return (
                PropertyReport {
                    name: name.into(),
                    kind: "meaningful_choice".into(),
                    verdict: Verdict::BoundedUnknown,
                    detail: format!(
                        "no overlap seen in {} explored states, but exploration hit max_states (fail-closed)",
                        graph.states.len()
                    ),
                    trace: Vec::new(),
                    cycle: Vec::new(),
                    trace_replayed: false,
                },
                audit,
            );
        }
        let (witness_key, &witness_sid) = map_a.iter().next().unwrap();
        let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, witness_sid);
        let (trace, replayed) =
            graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
        let b_sample = map_b.keys().next().unwrap();
        return (
            PropertyReport {
                name: name.into(),
                kind: "meaningful_choice".into(),
                verdict: Verdict::Pass,
                detail: format!(
                    "strictly distinct convergence outcomes: branch A ({} outcome(s), e.g. {}) disjoint from branch B ({} outcome(s), e.g. {})",
                    map_a.len(),
                    format_tuple(witness_key),
                    map_b.len(),
                    format_tuple(b_sample)
                ),
                trace,
                cycle: Vec::new(),
                trace_replayed: replayed,
            },
            audit,
        );
    }

    // Non-strict: O(C_A) != O(C_B)
    let diff_a = keys_a.difference(&keys_b).next().copied();
    let diff_b = keys_b.difference(&keys_a).next().copied();
    if let Some(unique) = diff_a.or(diff_b) {
        let sid = if diff_a.is_some() {
            map_a[unique]
        } else {
            map_b[unique]
        };
        let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sid);
        let (trace, replayed) =
            graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
        return (
            PropertyReport {
                name: name.into(),
                kind: "meaningful_choice".into(),
                verdict: Verdict::Pass,
                detail: format!(
                    "meaningful divergence confirmed: branch A has {} outcome(s), branch B has {} outcome(s); distinguishing outcome {}",
                    map_a.len(),
                    map_b.len(),
                    format_tuple(unique)
                ),
                trace,
                cycle: Vec::new(),
                trace_replayed: replayed,
            },
            audit,
        );
    }

    // Both branches arrived with the EXACT same set of observable tuples -> illusion of choice!
    let verdict = if graph.truncated {
        Verdict::BoundedUnknown
    } else {
        Verdict::Fail
    };
    let (sample_key, &sample_sid) = map_a.iter().next().unwrap();
    let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sample_sid);
    let (trace, replayed) =
        graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
    let rendered: Vec<String> = map_a.keys().map(|k| format_tuple(k)).collect();
    (
        PropertyReport {
            name: name.into(),
            kind: "meaningful_choice".into(),
            verdict,
            detail: format!(
                "illusion of choice: both branches converge to the exact same observable set [{}] (e.g. {})",
                rendered.join(", "),
                format_tuple(sample_key)
            ),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        },
        audit,
    )
}

pub(crate) fn check_reaction_coverage(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    convergence: &IrExpr,
    observables: &[(IrExpr, IrType)],
    min_distinct: usize,
    nav_cache: &mut NavCache,
) -> (PropertyReport, ConvergenceAudit) {
    let conv_nav = expr_uses_nav(convergence);
    let mut map: BTreeMap<Vec<String>, usize> = BTreeMap::new();
    for (sid, st) in graph.states.iter().enumerate() {
        if !eval_expr_on_cached(prog, st, sid, convergence, conv_nav, nav_cache) {
            continue;
        }
        let Some(tuple) = eval_observable_tuple(prog, st, observables) else {
            continue;
        };
        map.entry(tuple).or_insert(sid);
    }

    let outcomes = build_audit_entries(prog, graph, &map);
    let count = outcomes.len();
    let sample_trace = outcomes
        .first()
        .map(|o| (o.trace.clone(), o.trace_replayed))
        .unwrap_or_else(|| (Vec::new(), true));
    let all_replayed = outcomes.iter().all(|o| o.trace_replayed);
    let rendered: Vec<String> = outcomes.iter().map(|o| format_tuple(&o.tuple)).collect();
    let audit = ConvergenceAudit {
        property_name: name.to_string(),
        kind: "reaction_coverage".to_string(),
        distinct_outcomes: count,
        outcomes,
    };

    if count >= min_distinct {
        (
            PropertyReport {
                name: name.into(),
                kind: "reaction_coverage".into(),
                verdict: Verdict::Pass,
                detail: format!(
                    "{count} distinct convergence outcome(s) reached (required >= {min_distinct}): [{}]",
                    rendered.join(", ")
                ),
                trace: sample_trace.0,
                cycle: Vec::new(),
                trace_replayed: all_replayed,
            },
            audit,
        )
    } else {
        let verdict = if graph.truncated {
            Verdict::BoundedUnknown
        } else {
            Verdict::Fail
        };
        (
            PropertyReport {
                name: name.into(),
                kind: "reaction_coverage".into(),
                verdict,
                detail: format!(
                    "only {count} distinct convergence outcome(s) reached, below min_distinct={min_distinct}: [{}]",
                    rendered.join(", ")
                ),
                trace: sample_trace.0,
                cycle: Vec::new(),
                trace_replayed: all_replayed,
            },
            audit,
        )
    }
}
