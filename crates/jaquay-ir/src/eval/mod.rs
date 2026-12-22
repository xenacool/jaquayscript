//! Canonical operational semantics for JaquayScript (shared by checker and host runtime, I1).

mod action;
mod diagnostics;
mod dialogue;
mod expr;

pub use action::{
    available_action_picks, check_var_frame, execute_specific_action,
    execute_specific_action_sampled, execute_specific_action_with_args,
    execute_specific_action_with_picks,
};
pub use diagnostics::{explain_blocked_action, explain_blocked_dialogue};
pub use dialogue::{
    advance_dialogue_to_pause, eval_check_active_modifiers, eval_check_pass_prob,
    interjections_fired_by_ambient, interjections_fired_by_dialogue_step, is_white_check_reopened,
    passives_fired_by_ambient, passives_fired_by_dialogue_step,
};
pub use expr::{eval_bool, eval_bool_with_nav, eval_expr, open_nav_adjacency};

use action::*;
use crate::bitset::BitSet256;
use crate::error::RuntimeError;
use crate::{ir_program::*, ir_values::*};
use diagnostics::*;
use dialogue::*;
use expr::*;

pub const MAX_DIALOGUE_STEPS_PER_TURN: usize = 256;

#[derive(Clone, Copy)]
pub struct EvalCtx<'a> {
    pub prog: &'a CompiledProgram,
    pub state: &'a WorldState,
    pub post_state: Option<&'a WorldState>,
    pub old_vars: Option<&'a [Value]>,
    pub quant_bindings: &'a [(&'a str, u16)],
    /// Values of action parameters and `choose`-bound locals (`IrExpr::Local`).
    pub locals: &'a [Value],
}

impl<'a> EvalCtx<'a> {
    /// Plain state-predicate context (no post-state, no old vars, no locals).
    pub fn new(prog: &'a CompiledProgram, state: &'a WorldState) -> Self {
        Self {
            prog,
            state,
            post_state: None,
            old_vars: None,
            quant_bindings: &[],
            locals: &[],
        }
    }
}

/// Computes the reachable region bitset from `start` under open adjacency `adj` (`<= 256` regions).
pub fn nav_reachable_mask(start: u32, adj: &[BitSet256]) -> BitSet256 {
    if (start as usize) >= adj.len() {
        return BitSet256::EMPTY;
    }
    let mut reached = BitSet256::singleton(start);
    let mut frontier = reached;
    while !frontier.is_empty() {
        let mut next = BitSet256::EMPTY;
        for u in frontier.iter_ones() {
            if let Some(&row) = adj.get(u as usize) {
                next |= row;
            }
        }
        frontier = next.diff(reached);
        reached |= frontier;
    }
    reached
}

/// Evaluates open outgoing nav neighbors ONLY from region `from` (skips edges from other
/// regions). Used in `step_all_enabled` when no action/node precondition reads full nav adjacency.
pub(super) fn open_nav_neighbors_from(
    prog: &CompiledProgram,
    state: &WorldState,
    from: u16,
) -> Result<BitSet256, RuntimeViolation> {
    let mut mask = BitSet256::EMPTY;
    let ctx = EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars: None,
        quant_bindings: &[],
        locals: &[],
    };
    for e in &prog.nav_edges {
        if e.from != from {
            continue;
        }
        let open = match &e.guard {
            IrExpr::Const(Value::Bool(b)) => *b,
            guard => eval_bool_inner(guard, ctx, None)?,
        };
        if open {
            mask.set(e.to as u32);
        }
    }
    Ok(mask)
}

/// Returns `true` if any action precondition or dialogue node precondition/measure in `prog`
/// references NavMap reachability/adjacency (so full adjacency should be cached during stepping).
pub fn step_preconditions_use_nav(prog: &CompiledProgram) -> bool {
    prog.actions
        .iter()
        .any(|a| a.requires.iter().any(|c| expr_uses_nav(&c.expr)))
        || prog.nodes.iter().any(|n| {
            n.requires.iter().any(|c| expr_uses_nav(&c.expr))
                || n.decreases.as_ref().is_some_and(expr_uses_nav)
        })
}

/// Returns `true` if `expr` may evaluate NavMap reachability/adjacency predicates (directly or
/// transitively through `enabled(...)`).
pub fn expr_uses_nav(expr: &IrExpr) -> bool {
    expr.any_node(|n| {
        matches!(
            n,
            IrExpr::Adjacent(_, _)
                | IrExpr::Reachable(_, _)
                | IrExpr::CanReach(_)
                | IrExpr::Enabled(_)
        )
    })
}

pub fn current_region(prog: &CompiledProgram, state: &WorldState) -> Option<u16> {
    let vid = prog.loc_var_id?;
    match state.vars[vid as usize] {
        Value::Region(r) => Some(r),
        _ => None,
    }
}

/// Side-channel coverage collected during checker exploration without mutating `WorldState`.
#[derive(Debug, Default)]
pub struct StepCoverage {
    pub do_fired: Vec<(u16, Option<String>)>,
    pub nodes_visited: BitSet256,
    pub match_arms_hit: Vec<(u16, u16)>,
    pub interjections_hit: Vec<u16>,
    pub passives_hit: Vec<u16>,
}

pub(super) fn eval_emit_effect(
    prog: &CompiledProgram,
    name: &str,
    args: &[IrEmitArg],
    ctx: EvalCtx<'_>,
    collect_output: bool,
) -> Result<Option<EmittedEffect>, RuntimeViolation> {
    let mut evaluated = if collect_output {
        Vec::with_capacity(args.len())
    } else {
        Vec::new()
    };
    for a in args {
        match a {
            IrEmitArg::Str(s) => {
                if collect_output {
                    evaluated.push(EffectArg::Str(s.clone()));
                }
            }
            IrEmitArg::Expr { expr, ty } => {
                // Always evaluate expression args even when `collect_output == false` so runtime
                // errors (e.g. DivByZero, OOB list index) fail closed identically in checker & runtime.
                let val = eval_expr_inner(expr, ctx, None)?;
                if collect_output {
                    let arg = match (ty, val) {
                        (_, Value::Bool(b)) => EffectArg::Bool(b),
                        (_, Value::Int(n)) => EffectArg::Int(n),
                        (IrType::Enum(eid), Value::Enum(vid)) => EffectArg::Enum {
                            enum_name: prog.enums[*eid as usize].name.clone(),
                            variant: prog.enums[*eid as usize].variants[vid as usize].clone(),
                        },
                        (IrType::Region, Value::Region(rid)) => {
                            EffectArg::Region(prog.regions[rid as usize].clone())
                        }
                        _ => EffectArg::Formatted(prog.format_value(ty, val)),
                    };
                    evaluated.push(arg);
                }
            }
        }
    }
    if collect_output {
        Ok(Some(EmittedEffect {
            name: name.to_string(),
            args: evaluated,
        }))
    } else {
        Ok(None)
    }
}

pub(super) fn format_uncovered_match(
    prog: &CompiledProgram,
    table_id: u16,
    ctx: EvalCtx<'_>,
) -> RuntimeViolation {
    let table = &prog.reaction_tables[table_id as usize];
    let mut parts = Vec::with_capacity(table.scrutinees.len());
    for (expr, ty) in table.scrutinees.iter().zip(table.scrutinee_types.iter()) {
        match eval_expr_inner(expr, ctx, None) {
            Ok(v) => parts.push(prog.format_value(ty, v)),
            Err(v) => return v,
        }
    }
    let tuple = if parts.len() == 1 {
        parts.into_iter().next().unwrap()
    } else {
        format!("({})", parts.join(", "))
    };
    RuntimeViolation::UncoveredMatch {
        table: table.name.clone(),
        tuple,
    }
}

/// Enumerates ALL enabled transitions from `state` in the product state space
/// `(WorldState × NavMap × Dialogue)`.
pub fn step_all_enabled(prog: &CompiledProgram, state: &WorldState) -> Vec<StepOutput> {
    let mut out = Vec::new();
    let full_nav = step_preconditions_use_nav(prog);
    step_all_enabled_inner(prog, state, true, full_nav, false, None, &mut out);
    out
}

/// Checker-optimized variant of `step_all_enabled`: skips entering zero-state-cost `ambient`
/// dialogue nodes (verified separately in the post-reachability ambient audit), reuses `out`,
/// and records side-channel coverage.
pub fn step_all_enabled_for_checker(
    prog: &CompiledProgram,
    state: &WorldState,
    full_nav: bool,
    coverage: &mut StepCoverage,
    out: &mut Vec<StepOutput>,
) {
    out.clear();
    step_all_enabled_inner(prog, state, false, full_nav, true, Some(coverage), out);
}

/// Enters a specific `ambient` dialogue node from non-dialogue `state` for zero-state-cost
/// post-reachability verification, recording coverage and runtime violations without mutating
/// the global state graph.
pub fn enter_dialogue_for_checker(
    prog: &CompiledProgram,
    state: &WorldState,
    node_id: u16,
    coverage: &mut StepCoverage,
    out: &mut Vec<StepOutput>,
) {
    out.clear();
    let node = &prog.nodes[node_id as usize];
    let Some(loc_r) = node.location else {
        return;
    };
    if current_region(prog, state) != Some(loc_r) {
        return;
    }
    let full_nav = step_preconditions_use_nav(prog);
    let cached_nav_buf = if full_nav {
        open_nav_adjacency(prog, state).ok()
    } else {
        None
    };
    let cached_nav = cached_nav_buf.as_deref();
    let violation_step = |viol| StepOutput {
        next_state: state.clone(),
        label: TransitionLabel::EnterDialogue {
            node_id,
            outcomes: Vec::new(),
            outcome_weights: Vec::new(),
        },
        emitted_events: Vec::new(),
        emitted_effects: Vec::new(),
        dialogue_lines: Vec::new(),
        violation: Some(viol),
    };
    match node_requires_holds(prog, state, node, cached_nav) {
        Ok(false) => return,
        Err(viol) => {
            out.push(violation_step(viol));
            return;
        }
        Ok(true) => {}
    }
    let entry_measure = match eval_measure(prog, state, node_id, Some(&state.vars), cached_nav) {
        Ok(m) => m,
        Err(viol) => {
            out.push(violation_step(viol));
            return;
        }
    };
    let mut entered = state.clone();
    mark_visit(prog, &mut entered, node_id, Some(&mut coverage.nodes_visited));
    entered.dialogue = Some(DialogueCursor {
        node_id,
        pc: 0,
        detour_stack: 0,
        entry_node: node_id,
        entry_vars: state.vars.clone(),
        entry_measure,
        saved_measures: Vec::new(),
    });
    for adv in advance_dialogue_branches_inner(prog, entered, false, Some(coverage)) {
        out.push(StepOutput {
            next_state: adv.state,
            label: TransitionLabel::EnterDialogue {
                node_id,
                outcomes: adv.outcomes,
                outcome_weights: adv.outcome_weights,
            },
            emitted_events: adv.events,
            emitted_effects: adv.effects,
            dialogue_lines: adv.lines,
            violation: adv.violation,
        });
    }
}

pub(super) fn step_all_enabled_inner(
    prog: &CompiledProgram,
    state: &WorldState,
    collect_output: bool,
    full_nav: bool,
    skip_ambient: bool,
    mut coverage: Option<&mut StepCoverage>,
    out: &mut Vec<StepOutput>,
) {
    if let Some(cursor) = &state.dialogue {
        step_dialogue_choices(prog, state, cursor, collect_output, coverage, out);
        return;
    }

    let cur_region = current_region(prog, state);
    let mut cached_nav_buf: Option<Vec<BitSet256>> = None;

    // 1. NavMap Move transitions along open edges from current region
    if let (Some(loc_vid), Some(cur_r)) = (prog.loc_var_id, cur_region) {
        let neighbors_res = if full_nav {
            open_nav_adjacency(prog, state).map(|adj| {
                let n = adj[cur_r as usize];
                cached_nav_buf = Some(adj);
                n
            })
        } else {
            open_nav_neighbors_from(prog, state, cur_r)
        };
        match neighbors_res {
            Ok(neighbors) => {
                let len = prog.regions.len();
                for to in neighbors.iter_ones() {
                    if (to as usize) < len {
                        let mut next = state.clone();
                        next.vars.set(loc_vid as usize, Value::Region(to as u16));
                        out.push(StepOutput {
                            next_state: next,
                            label: TransitionLabel::Move {
                                from: cur_r,
                                to: to as u16,
                            },
                            emitted_events: Vec::new(),
                            emitted_effects: Vec::new(),
                            dialogue_lines: Vec::new(),
                            violation: None,
                        });
                    }
                }
            }
            Err(viol) => {
                out.push(StepOutput {
                    next_state: state.clone(),
                    label: TransitionLabel::Move {
                        from: cur_r,
                        to: cur_r,
                    },
                    emitted_events: Vec::new(),
                    emitted_effects: Vec::new(),
                    dialogue_lines: Vec::new(),
                    violation: Some(viol),
                });
            }
        }
    }

    let cached_nav: Option<&[BitSet256]> = cached_nav_buf.as_deref();

    // 2. World & Host Actions (one transition family per concrete argument tuple)
    for act in &prog.actions {
        for_each_action_arg_tuple(prog, act.id, |args| {
            match action_requires_holds(prog, state, act, args, cached_nav) {
                Ok(false) => return true,
                Err(viol) => {
                    out.push(StepOutput {
                        next_state: state.clone(),
                        label: TransitionLabel::Action {
                            action_id: act.id,
                            branch: None,
                            args: args.to_vec(),
                            picks: Vec::new(),
                        },
                        emitted_events: Vec::new(),
                        emitted_effects: Vec::new(),
                        dialogue_lines: Vec::new(),
                        violation: Some(viol),
                    });
                    return true;
                }
                Ok(true) => {}
            }
            for b in run_action(prog, state, act, args, None, collect_output) {
                if let Some(cov) = coverage.as_deref_mut()
                    && !b.match_arms_hit.is_empty()
                {
                    cov.match_arms_hit.extend_from_slice(&b.match_arms_hit);
                }
                out.push(StepOutput {
                    next_state: b.state,
                    label: TransitionLabel::Action {
                        action_id: act.id,
                        branch: b.branch,
                        args: args.to_vec(),
                        picks: b.picks,
                    },
                    emitted_events: b.events,
                    emitted_effects: b.effects,
                    dialogue_lines: Vec::new(),
                    violation: b.violation,
                });
            }
            true
        });
    }

    // 3. Enter Dialogue nodes bound to current region
    for node in &prog.nodes {
        if skip_ambient && node.ambient {
            continue;
        }
        let Some(loc_r) = node.location else {
            continue;
        };
        if cur_region != Some(loc_r) {
            continue;
        }
        let enabled = node_requires_holds(prog, state, node, cached_nav);
        let violation_step = |viol| StepOutput {
            next_state: state.clone(),
            label: TransitionLabel::EnterDialogue {
                node_id: node.id,
                outcomes: Vec::new(),
                outcome_weights: Vec::new(),
            },
            emitted_events: Vec::new(),
            emitted_effects: Vec::new(),
            dialogue_lines: Vec::new(),
            violation: Some(viol),
        };
        match enabled {
            Ok(false) => continue,
            Err(viol) => {
                out.push(violation_step(viol));
                continue;
            }
            Ok(true) => {}
        }
        let entry_measure = match eval_measure(prog, state, node.id, Some(&state.vars), cached_nav)
        {
            Ok(m) => m,
            Err(viol) => {
                out.push(violation_step(viol));
                continue;
            }
        };

        let mut entered = state.clone();
        mark_visit(
            prog,
            &mut entered,
            node.id,
            coverage.as_deref_mut().map(|c| &mut c.nodes_visited),
        );
        entered.dialogue = Some(DialogueCursor {
            node_id: node.id,
            pc: 0,
            detour_stack: 0,
            entry_node: node.id,
            entry_vars: state.vars.clone(),
            entry_measure,
            saved_measures: Vec::new(),
        });
        let branches = advance_dialogue_branches_inner(
            prog,
            entered,
            collect_output,
            coverage.as_deref_mut(),
        );
        for adv in branches {
            out.push(StepOutput {
                next_state: adv.state,
                label: TransitionLabel::EnterDialogue {
                    node_id: node.id,
                    outcomes: adv.outcomes,
                    outcome_weights: adv.outcome_weights,
                },
                emitted_events: adv.events,
                emitted_effects: adv.effects,
                dialogue_lines: adv.lines,
                violation: adv.violation,
            });
        }
    }
}

/// Hard-Core Invariant I5: independently replays a sequence of `TransitionLabel`s from
/// the initial state using the exact canonical operational semantics, returning the final state.
pub fn replay_trace(
    prog: &CompiledProgram,
    labels: &[TransitionLabel],
) -> Result<(WorldState, Option<RuntimeViolation>), RuntimeError> {
    replay_trace_from(prog, &prog.initial_state(), labels)
}

/// Independently replays `labels` starting from a concrete root `start` state (used for
/// multi-root `one_of` initializers and compositional `zone` entry states).
pub fn replay_trace_from(
    prog: &CompiledProgram,
    start: &WorldState,
    labels: &[TransitionLabel],
) -> Result<(WorldState, Option<RuntimeViolation>), RuntimeError> {
    let mut cur = start.clone();
    for (step_idx, lbl) in labels.iter().enumerate() {
        let enabled = step_all_enabled(prog, &cur);
        let matched = enabled.into_iter().find(|s| &s.label == lbl).ok_or_else(|| {
            RuntimeError::ReplayMismatch {
                step: step_idx,
                detail: format!(
                    "transition '{}' is not enabled in state ({})",
                    prog.format_label(lbl),
                    prog.format_state(&cur)
                ),
            }
        })?;
        cur = matched.next_state;
        if matched.violation.is_some() {
            return Ok((cur, matched.violation));
        }
    }
    Ok((cur, None))
}
