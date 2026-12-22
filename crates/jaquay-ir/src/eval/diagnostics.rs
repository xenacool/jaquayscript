//! Precondition checking and structured `BlockReason` diagnostics.

use super::*;
use crate::bitset::BitSet256;
use crate::{ir_program::*, ir_stmts::*, ir_values::*};

pub(super) fn action_requires_holds(
    prog: &CompiledProgram,
    state: &WorldState,
    act: &IrAction,
    args: &[Value],
    cached_nav: Option<&[BitSet256]>,
) -> Result<bool, RuntimeViolation> {
    let ctx = ctx_with(prog, state, None, args);
    for clause in &act.requires {
        if !eval_bool_inner(&clause.expr, ctx, cached_nav)? {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn node_requires_holds(
    prog: &CompiledProgram,
    state: &WorldState,
    node: &IrDialogueNode,
    cached_nav: Option<&[BitSet256]>,
) -> Result<bool, RuntimeViolation> {
    let ctx = EvalCtx::new(prog, state);
    for clause in &node.requires {
        if !eval_bool_inner(&clause.expr, ctx, cached_nav)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Evaluates every `requires` clause for `action_id` with `args` in `state` and returns a
/// structured [`BlockReason`] if the action cannot currently execute, or `None` if enabled.
///
/// Unlike fast-path stepping, this never short-circuits on the first `false` clause: all
/// failing `requires` clauses are reported in declaration order with their source line,
/// rendered expression, and optional author `else "..."` hint.
pub fn explain_blocked_action(
    prog: &CompiledProgram,
    state: &WorldState,
    action_id: u16,
    args: &[Value],
) -> Option<BlockReason> {
    let Some(act) = prog.actions.get(action_id as usize) else {
        return Some(BlockReason::UnknownAction { action_id });
    };
    if let Some(d) = &state.dialogue {
        let active_node_title = prog
            .nodes
            .get(d.node_id as usize)
            .map(|n| n.title.clone())
            .unwrap_or_else(|| format!("node#{}", d.node_id));
        return Some(BlockReason::InDialogue {
            active_node_id: d.node_id,
            active_node_title,
        });
    }
    if args.len() != act.params.len() {
        return Some(BlockReason::WrongArity {
            expected: act.params.len(),
            got: args.len(),
        });
    }
    for (param_index, (a, p)) in args.iter().zip(act.params.iter()).enumerate() {
        if !prog.value_in_param_domain(&p.ty, *a) {
            return Some(BlockReason::InvalidArg {
                param_index,
                param_name: p.name.clone(),
            });
        }
    }
    let nav_storage = if act.requires.iter().any(|c| expr_uses_nav(&c.expr)) {
        match open_nav_adjacency(prog, state) {
            Ok(adj) => Some(adj),
            Err(v) => {
                return Some(BlockReason::EvalError {
                    clause_index: 0,
                    line: act.requires.first().map(|c| c.line).unwrap_or(0),
                    detail: format!("{v:?}"),
                });
            }
        }
    } else {
        None
    };
    let cached_nav = nav_storage.as_deref();
    let ctx = ctx_with(prog, state, None, args);
    let mut failed = Vec::new();
    for (clause_index, clause) in act.requires.iter().enumerate() {
        match eval_bool_inner(&clause.expr, ctx, cached_nav) {
            Ok(true) => {}
            Ok(false) => failed.push(FailedClause {
                clause_index,
                line: clause.line,
                expr: crate::render::render_expr_with_params(prog, &clause.expr, &act.params),
                hint: clause.hint.clone(),
            }),
            Err(v) => {
                return Some(BlockReason::EvalError {
                    clause_index,
                    line: clause.line,
                    detail: format!("{v:?}"),
                });
            }
        }
    }
    if failed.is_empty() {
        None
    } else {
        Some(BlockReason::FailedRequires { clauses: failed })
    }
}

/// Evaluates location binding and every `requires` clause for dialogue `node_id` in `state` and
/// returns a structured [`BlockReason`] if the dialogue cannot currently be entered, or `None`
/// if enabled.
///
/// All failing `requires` clauses are reported in declaration order (no short-circuiting).
pub fn explain_blocked_dialogue(
    prog: &CompiledProgram,
    state: &WorldState,
    node_id: u16,
) -> Option<BlockReason> {
    let Some(node) = prog.nodes.get(node_id as usize) else {
        return Some(BlockReason::UnknownDialogue { node_id });
    };
    if let Some(d) = &state.dialogue {
        let active_node_title = prog
            .nodes
            .get(d.node_id as usize)
            .map(|n| n.title.clone())
            .unwrap_or_else(|| format!("node#{}", d.node_id));
        return Some(BlockReason::InDialogue {
            active_node_id: d.node_id,
            active_node_title,
        });
    }
    let Some(req_region) = node.location else {
        return Some(BlockReason::NotLocationBound {
            node_title: node.title.clone(),
        });
    };
    let cur = current_region(prog, state);
    if cur != Some(req_region) {
        let required_region_name = prog
            .regions
            .get(req_region as usize)
            .cloned()
            .unwrap_or_else(|| format!("region#{req_region}"));
        return Some(BlockReason::WrongLocation {
            required_region: req_region,
            required_region_name,
            current_region: cur,
        });
    }
    let nav_storage = if node.requires.iter().any(|c| expr_uses_nav(&c.expr)) {
        match open_nav_adjacency(prog, state) {
            Ok(adj) => Some(adj),
            Err(v) => {
                return Some(BlockReason::EvalError {
                    clause_index: 0,
                    line: node.requires.first().map(|c| c.line).unwrap_or(0),
                    detail: format!("{v:?}"),
                });
            }
        }
    } else {
        None
    };
    let cached_nav = nav_storage.as_deref();
    let ctx = EvalCtx::new(prog, state);
    let mut failed = Vec::new();
    for (clause_index, clause) in node.requires.iter().enumerate() {
        match eval_bool_inner(&clause.expr, ctx, cached_nav) {
            Ok(true) => {}
            Ok(false) => failed.push(FailedClause {
                clause_index,
                line: clause.line,
                expr: crate::render::render_expr(prog, &clause.expr),
                hint: clause.hint.clone(),
            }),
            Err(v) => {
                return Some(BlockReason::EvalError {
                    clause_index,
                    line: clause.line,
                    detail: format!("{v:?}"),
                });
            }
        }
    }
    if failed.is_empty() {
        None
    } else {
        Some(BlockReason::FailedRequires { clauses: failed })
    }
}
