//! Explicit CTL fixed-point model checker and witness/counterexample trace extractor.
//!
//! Mirrors the verified semantics in `proofs/metatheory/JaquayMetatheory/Temporal.lean`.

use crate::{NavCache, PropertyReport, StateGraph, Verdict, bounded_unknown, eval_expr_on_cached};
use jaquay_ir::{CompiledProgram, EvalCtx, IrCtlFormula, IrExpr, eval_bool_with_nav, expr_uses_nav};
use std::collections::VecDeque;

// --- CTL Fixed-Point Evaluator (mirrors `proofs/metatheory/JaquayMetatheory/Temporal.lean`) ---

pub(crate) fn eval_ctl_set(
    prog: &CompiledProgram,
    graph: &StateGraph,
    formula: &IrCtlFormula,
    nav_cache: &mut NavCache,
) -> Vec<bool> {
    eval_ctl_set_batch(graph, formula, &mut |e| {
        let uses_nav = expr_uses_nav(e);
        if !uses_nav {
            return graph
                .states
                .iter()
                .map(|st| eval_bool_with_nav(e, EvalCtx::new(prog, st), None).unwrap_or(false))
                .collect();
        }
        graph
            .states
            .iter()
            .enumerate()
            .map(|(sid, st)| eval_expr_on_cached(prog, st, sid, e, true, nav_cache))
            .collect()
    })
}

/// CTL set semantics over `graph`, with atomic predicates decided by `atom(expr, state_id)`.
/// Terminal states (no successors) implicitly stutter on themselves.
pub(crate) fn eval_ctl_set_with(
    graph: &StateGraph,
    formula: &IrCtlFormula,
    atom: &dyn Fn(&IrExpr, usize) -> bool,
) -> Vec<bool> {
    let n = graph.states.len();
    eval_ctl_set_batch(graph, formula, &mut |e| {
        (0..n).map(|sid| atom(e, sid)).collect()
    })
}

fn eval_ctl_set_batch(
    graph: &StateGraph,
    formula: &IrCtlFormula,
    eval_atom: &mut dyn FnMut(&IrExpr) -> Vec<bool>,
) -> Vec<bool> {
    let n = graph.states.len();
    match formula {
        IrCtlFormula::Atom(e) => eval_atom(e),
        IrCtlFormula::Not(a) => {
            let mut sa = eval_ctl_set_batch(graph, a, eval_atom);
            for b in &mut sa {
                *b = !*b;
            }
            sa
        }
        IrCtlFormula::And(a, b) => {
            let mut sa = eval_ctl_set_batch(graph, a, eval_atom);
            let sb = eval_ctl_set_batch(graph, b, eval_atom);
            for i in 0..n {
                sa[i] = sa[i] && sb[i];
            }
            sa
        }
        IrCtlFormula::Or(a, b) => {
            let mut sa = eval_ctl_set_batch(graph, a, eval_atom);
            let sb = eval_ctl_set_batch(graph, b, eval_atom);
            for i in 0..n {
                sa[i] = sa[i] || sb[i];
            }
            sa
        }
        IrCtlFormula::Implies(a, b) => {
            let mut sa = eval_ctl_set_batch(graph, a, eval_atom);
            let sb = eval_ctl_set_batch(graph, b, eval_atom);
            for i in 0..n {
                sa[i] = !sa[i] || sb[i];
            }
            sa
        }
        IrCtlFormula::EF(phi) => {
            // Backward BFS least fixed point (proved sound & complete in `Temporal.lean`!)
            let mut sat = eval_ctl_set_batch(graph, phi, eval_atom);
            let mut q = VecDeque::new();
            for (i, &b) in sat.iter().enumerate() {
                if b {
                    q.push_back(i);
                }
            }
            while let Some(s) = q.pop_front() {
                for &p in &graph.preds[s] {
                    if !sat[p] {
                        sat[p] = true;
                        q.push_back(p);
                    }
                }
            }
            sat
        }
        IrCtlFormula::AG(phi) => {
            // AG phi === !EF(!phi)
            let mut bad = eval_ctl_set_batch(graph, phi, eval_atom);
            let mut q = VecDeque::new();
            for (i, b) in bad.iter_mut().enumerate() {
                *b = !*b;
                if *b {
                    q.push_back(i);
                }
            }
            while let Some(s) = q.pop_front() {
                for &p in &graph.preds[s] {
                    if !bad[p] {
                        bad[p] = true;
                        q.push_back(p);
                    }
                }
            }
            for b in &mut bad {
                *b = !*b;
            }
            bad
        }
        IrCtlFormula::EU(phi, psi) => {
            let p_sat = eval_ctl_set_batch(graph, phi, eval_atom);
            let mut sat = eval_ctl_set_batch(graph, psi, eval_atom);
            let mut q = VecDeque::new();
            for (i, &b) in sat.iter().enumerate() {
                if b {
                    q.push_back(i);
                }
            }
            while let Some(s) = q.pop_front() {
                for &pred in &graph.preds[s] {
                    if !sat[pred] && p_sat[pred] {
                        sat[pred] = true;
                        q.push_back(pred);
                    }
                }
            }
            sat
        }
        IrCtlFormula::EG(phi) => {
            // Greatest fixed point: keep states in phi with at least one successor in Z
            // (terminal states implicitly stutter on themselves).
            let mut z = eval_ctl_set_batch(graph, phi, eval_atom);
            loop {
                let mut changed = false;
                for s in 0..n {
                    if z[s] && !graph.edges[s].is_empty() {
                        let has_succ_in_z = graph.edges[s].iter().any(|(_, t)| z[*t]);
                        if !has_succ_in_z {
                            z[s] = false;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            z
        }
        IrCtlFormula::AF(phi) => {
            // Least fixed point: Z_0 = phi; add s if s has >=1 successor and all successors are in Z.
            let mut z = eval_ctl_set_batch(graph, phi, eval_atom);
            loop {
                let mut changed = false;
                for s in 0..n {
                    if !z[s]
                        && !graph.edges[s].is_empty()
                        && graph.edges[s].iter().all(|(_, t)| z[*t])
                    {
                        z[s] = true;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            z
        }
        IrCtlFormula::AU(phi, psi) => {
            let p_sat = eval_ctl_set_batch(graph, phi, eval_atom);
            let mut z = eval_ctl_set_batch(graph, psi, eval_atom);
            loop {
                let mut changed = false;
                for s in 0..n {
                    if !z[s]
                        && p_sat[s]
                        && !graph.edges[s].is_empty()
                        && graph.edges[s].iter().all(|(_, t)| z[*t])
                    {
                        z[s] = true;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            z
        }
        IrCtlFormula::EX(phi) => {
            // Terminal states stutter on themselves (`s -> s`).
            let p_sat = eval_ctl_set_batch(graph, phi, eval_atom);
            (0..n)
                .map(|s| {
                    if graph.edges[s].is_empty() {
                        p_sat[s]
                    } else {
                        graph.edges[s].iter().any(|(_, t)| p_sat[*t])
                    }
                })
                .collect()
        }
        IrCtlFormula::AX(phi) => {
            // AX phi === !EX(!phi), with terminal states stuttering on themselves.
            let p_sat = eval_ctl_set_batch(graph, phi, eval_atom);
            (0..n)
                .map(|s| {
                    if graph.edges[s].is_empty() {
                        p_sat[s]
                    } else {
                        graph.edges[s].iter().all(|(_, t)| p_sat[*t])
                    }
                })
                .collect()
        }
        IrCtlFormula::EW(phi, psi) => {
            // Greatest fixed point: nu Z. psi | (phi & EX Z)
            let p_sat = eval_ctl_set_batch(graph, phi, eval_atom);
            let q_sat = eval_ctl_set_batch(graph, psi, eval_atom);
            let mut z: Vec<bool> = (0..n).map(|s| q_sat[s] || p_sat[s]).collect();
            loop {
                let mut changed = false;
                for s in 0..n {
                    if z[s] && !q_sat[s] {
                        let ex_z = if graph.edges[s].is_empty() {
                            z[s]
                        } else {
                            graph.edges[s].iter().any(|(_, t)| z[*t])
                        };
                        if !(p_sat[s] && ex_z) {
                            z[s] = false;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            z
        }
        IrCtlFormula::AW(phi, psi) => {
            // Greatest fixed point: nu Z. psi | (phi & AX Z)
            let p_sat = eval_ctl_set_batch(graph, phi, eval_atom);
            let q_sat = eval_ctl_set_batch(graph, psi, eval_atom);
            let mut z: Vec<bool> = (0..n).map(|s| q_sat[s] || p_sat[s]).collect();
            loop {
                let mut changed = false;
                for s in 0..n {
                    if z[s] && !q_sat[s] {
                        let ax_z = if graph.edges[s].is_empty() {
                            z[s]
                        } else {
                            graph.edges[s].iter().all(|(_, t)| z[*t])
                        };
                        if !(p_sat[s] && ax_z) {
                            z[s] = false;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            z
        }
        IrCtlFormula::ER(phi, psi) => {
            // Greatest fixed point: nu Z. psi & (phi | EX Z)
            let p_sat = eval_ctl_set_batch(graph, phi, eval_atom);
            let mut z = eval_ctl_set_batch(graph, psi, eval_atom);
            loop {
                let mut changed = false;
                for s in 0..n {
                    if z[s] && !p_sat[s] {
                        let ex_z = if graph.edges[s].is_empty() {
                            z[s]
                        } else {
                            graph.edges[s].iter().any(|(_, t)| z[*t])
                        };
                        if !ex_z {
                            z[s] = false;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            z
        }
        IrCtlFormula::AR(phi, psi) => {
            // Greatest fixed point: nu Z. psi & (phi | AX Z) (dual to EU(!phi, !psi))
            let p_sat = eval_ctl_set_batch(graph, phi, eval_atom);
            let mut z = eval_ctl_set_batch(graph, psi, eval_atom);
            loop {
                let mut changed = false;
                for s in 0..n {
                    if z[s] && !p_sat[s] {
                        let ax_z = if graph.edges[s].is_empty() {
                            z[s]
                        } else {
                            graph.edges[s].iter().all(|(_, t)| z[*t])
                        };
                        if !ax_z {
                            z[s] = false;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            z
        }
    }
}

pub(crate) fn check_ctl(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    kind: &str,
    formula: &IrCtlFormula,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    if graph.truncated {
        return bounded_unknown(name, kind);
    }
    let sat = eval_ctl_set(prog, graph, formula, nav_cache);
    if let Some(failing_root) = (0..graph.num_roots).find(|&r| !sat[r]) {
        // When top-level is `AG(inner)`, pinpoint the exact violating reachable state for a crisp trace!
        let bad_sid = if let IrCtlFormula::AG(inner) = formula {
            let inner_sat = eval_ctl_set(prog, graph, inner, nav_cache);
            inner_sat.iter().position(|&b| !b).unwrap_or(failing_root)
        } else {
            failing_root
        };
        let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, bad_sid);
        let (trace, replayed) =
            graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
        let msg = if kind == "no_softlock" {
            format!(
                "SOFTLOCK DETECTED at state #{bad_sid} ({}) — no valid path to goal remains!",
                prog.format_state(&graph.states[bad_sid])
            )
        } else {
            format!(
                "CTL property failed at state #{bad_sid} ({})",
                prog.format_state(&graph.states[bad_sid])
            )
        };
        return PropertyReport {
            name: name.into(),
            kind: kind.into(),
            verdict: Verdict::Fail,
            detail: msg,
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        };
    }
    PropertyReport {
        name: name.into(),
        kind: kind.into(),
        verdict: Verdict::Pass,
        detail: format!(
            "verified across all {} reachable states",
            graph.states.len()
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

