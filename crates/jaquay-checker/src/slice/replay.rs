//! Concrete trace replay and counterexample/witness confirmation for sliced checks.

use super::SLICE_TAG_PREFIX;
use crate::{StateGraph, TraceStep};
use jaquay_ir::{
    BitSet256, CompiledProgram, EvalCtx, IrExpr, TransitionLabel, WorldState, eval_bool,
    step_all_enabled,
};

/// Checks whether concrete state `c` projects to abstract state `a` on all retained variables.
fn projects_to(c: &WorldState, a: &WorldState, abstract_mask: BitSet256) -> bool {
    for (idx, (&cv, &av)) in c.vars.iter().zip(a.vars.iter()).enumerate() {
        if !abstract_mask.contains(idx as u32) && cv != av {
            return false;
        }
    }
    true
}

/// Matches an abstract transition label (potentially carrying synthetic `__slice_*` tags) against
/// a concrete transition label enabled in the full program.
fn label_matches_abstract(concrete: &TransitionLabel, abstract_lbl: &TransitionLabel) -> bool {
    match (concrete, abstract_lbl) {
        (
            TransitionLabel::Move { from: f1, to: t1 },
            TransitionLabel::Move { from: f2, to: t2 },
        ) => f1 == f2 && t1 == t2,
        (
            TransitionLabel::Action {
                action_id: a1,
                branch: b1,
                args: args1,
                picks: p1,
            },
            TransitionLabel::Action {
                action_id: a2,
                branch: b2,
                args: args2,
                picks: p2,
            },
        ) => {
            if a1 != a2 || args1 != args2 || p1 != p2 {
                return false;
            }
            match b2 {
                Some(tag) if tag.starts_with(SLICE_TAG_PREFIX) => true,
                _ => b1 == b2,
            }
        }
        (
            TransitionLabel::EnterDialogue {
                node_id: n1,
                outcomes: o1,
                ..
            },
            TransitionLabel::EnterDialogue {
                node_id: n2,
                outcomes: o2,
                ..
            },
        ) => {
            if n1 != n2 {
                return false;
            }
            let non_slice_o2: Vec<&String> = o2
                .iter()
                .filter(|t| !t.starts_with(SLICE_TAG_PREFIX))
                .collect();
            let non_slice_o1: Vec<&String> = o1.iter().collect();
            non_slice_o1 == non_slice_o2
        }
        (
            TransitionLabel::ChooseDialogue {
                node_id: n1,
                choice_idx: c1,
                label: l1,
                outcomes: o1,
                ..
            },
            TransitionLabel::ChooseDialogue {
                node_id: n2,
                choice_idx: c2,
                label: l2,
                outcomes: o2,
                ..
            },
        ) => {
            if n1 != n2 || c1 != c2 || l1 != l2 {
                return false;
            }
            let non_slice_o2: Vec<&String> = o2
                .iter()
                .filter(|t| !t.starts_with(SLICE_TAG_PREFIX))
                .collect();
            let non_slice_o1: Vec<&String> = o1.iter().collect();
            non_slice_o1 == non_slice_o2
        }
        _ => false,
    }
}

/// Attempts to replay an abstract trace on the concrete program, returning the concrete final state
type ConcreteReplayResult = (
    WorldState,
    Option<(WorldState, TransitionLabel)>,
    Vec<TraceStep>,
);

/// and formatted trace if a valid concrete execution matches every step.
fn replay_abstract_trace_concrete(
    conc_prog: &CompiledProgram,
    abs_root: &WorldState,
    labels: &[TransitionLabel],
    abstract_mask: BitSet256,
) -> Option<ConcreteReplayResult> {
    for init in conc_prog.initial_states() {
        if !projects_to(&init, abs_root, abstract_mask) {
            continue;
        }
        let mut cur = init;
        let mut steps = Vec::with_capacity(labels.len());
        let mut prev_step: Option<(WorldState, TransitionLabel)> = None;
        let mut ok = true;
        for lbl in labels {
            let enabled = step_all_enabled(conc_prog, &cur);
            if let Some(m) = enabled
                .into_iter()
                .find(|s| s.violation.is_none() && label_matches_abstract(&s.label, lbl))
            {
                let prev = cur;
                cur = m.next_state;
                steps.push(TraceStep {
                    action: conc_prog.format_label(&m.label),
                    state_summary: conc_prog.format_state(&cur),
                });
                prev_step = Some((prev, m.label));
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            return Some((cur, prev_step, steps));
        }
    }
    None
}

pub(super) fn confirm_invariant_failure_concrete(
    conc_prog: &CompiledProgram,
    abs_prog: &CompiledProgram,
    graph: &StateGraph,
    abstract_mask: BitSet256,
    expr: &IrExpr,
) -> bool {
    for (sid, st) in graph.states.iter().enumerate() {
        let holds = eval_bool(expr, EvalCtx::new(abs_prog, st)).unwrap_or(false);
        if !holds {
            let (root_sid, labels) = graph.trace_root_and_labels_concrete(abs_prog, sid);
            if let Some((final_st, _, _)) = replay_abstract_trace_concrete(
                conc_prog,
                &graph.states[root_sid],
                &labels,
                abstract_mask,
            ) {
                let conc_holds =
                    eval_bool(expr, EvalCtx::new(conc_prog, &final_st)).unwrap_or(false);
                if !conc_holds {
                    return true;
                }
            }
            // Check only the first failing state (matching `check_invariant`'s counterexample).
            return false;
        }
    }
    false
}

pub(super) fn confirm_transition_failure_concrete(
    conc_prog: &CompiledProgram,
    abs_prog: &CompiledProgram,
    graph: &StateGraph,
    abstract_mask: BitSet256,
    expr: &IrExpr,
) -> bool {
    for (src_sid, outs) in graph.edges.iter().enumerate() {
        let src = &graph.states[src_sid];
        for (lbl, dst_sid) in outs {
            let dst = &graph.states[*dst_sid];
            let holds = eval_bool(
                expr,
                EvalCtx {
                    prog: abs_prog,
                    state: src,
                    post_state: Some(dst),
                    old_vars: Some(&src.vars),
                    quant_bindings: &[],
                    locals: &[],
                },
            )
            .unwrap_or(false);
            if !holds {
                let (root_sid, labels) =
                    graph.trace_root_and_labels_with_step(abs_prog, src_sid, lbl.clone());
                if let Some((final_st, Some((prev_st, _)), _)) = replay_abstract_trace_concrete(
                    conc_prog,
                    &graph.states[root_sid],
                    &labels,
                    abstract_mask,
                ) {
                    let conc_holds = eval_bool(
                        expr,
                        EvalCtx {
                            prog: conc_prog,
                            state: &prev_st,
                            post_state: Some(&final_st),
                            old_vars: Some(&prev_st.vars),
                            quant_bindings: &[],
                            locals: &[],
                        },
                    )
                    .unwrap_or(false);
                    if !conc_holds {
                        return true;
                    }
                }
                return false;
            }
        }
    }
    false
}

pub(super) fn confirm_reachable_witness_concrete(
    conc_prog: &CompiledProgram,
    abs_prog: &CompiledProgram,
    graph: &StateGraph,
    abstract_mask: BitSet256,
    expr: &IrExpr,
) -> Option<Vec<TraceStep>> {
    for (sid, st) in graph.states.iter().enumerate() {
        if eval_bool(expr, EvalCtx::new(abs_prog, st)).unwrap_or(false) {
            let (root_sid, labels) = graph.trace_root_and_labels_concrete(abs_prog, sid);
            if let Some((final_st, _, steps)) = replay_abstract_trace_concrete(
                conc_prog,
                &graph.states[root_sid],
                &labels,
                abstract_mask,
            ) && eval_bool(expr, EvalCtx::new(conc_prog, &final_st)).unwrap_or(false)
            {
                return Some(steps);
            }
        }
    }
    None
}
