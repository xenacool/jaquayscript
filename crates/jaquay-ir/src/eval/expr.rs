//! Expression evaluator (`eval_expr`, `eval_bool`).

use super::*;
use crate::bitset::BitSet256;
use crate::{ir_program::*, ir_values::*};
use jaquay_kernel::{self, v1};
use jaquay_lang::{BinaryOp, QuantKind, UnaryOp};

#[inline]
fn expect_bool(v: Value) -> Result<bool, RuntimeViolation> {
    match v {
        Value::Bool(b) => Ok(b),
        other => Err(RuntimeViolation::AssertionFailed {
            context: format!("expected bool, got {other:?}"),
        }),
    }
}

pub fn eval_bool(expr: &IrExpr, ctx: EvalCtx<'_>) -> Result<bool, RuntimeViolation> {
    eval_bool_inner(expr, ctx, None)
}

/// Evaluates a boolean expression, optionally reusing a precomputed open-nav adjacency slice for
/// `ctx.state` to avoid redundant `open_nav_adjacency` recomputation.
pub fn eval_bool_with_nav(
    expr: &IrExpr,
    ctx: EvalCtx<'_>,
    cached_nav: Option<&[BitSet256]>,
) -> Result<bool, RuntimeViolation> {
    eval_bool_inner(expr, ctx, cached_nav)
}

pub(super) fn eval_bool_inner(
    expr: &IrExpr,
    ctx: EvalCtx<'_>,
    cached_nav: Option<&[BitSet256]>,
) -> Result<bool, RuntimeViolation> {
    expect_bool(eval_expr_inner(expr, ctx, cached_nav)?)
}

/// Computes the open-adjacency bitmask table for all declared regions (`<= 256`).
pub fn open_nav_adjacency(
    prog: &CompiledProgram,
    state: &WorldState,
) -> Result<Vec<BitSet256>, RuntimeViolation> {
    let mut adj = vec![BitSet256::EMPTY; prog.regions.len()];
    let ctx = EvalCtx {
        prog,
        state,
        post_state: None,
        old_vars: None,
        quant_bindings: &[],
        locals: &[],
    };
    for e in &prog.nav_edges {
        let open = match &e.guard {
            IrExpr::Const(Value::Bool(b)) => *b,
            guard => expect_bool(eval_expr_inner(guard, ctx, None)?)?,
        };
        if open {
            adj[e.from as usize].set(e.to as u32);
        }
    }
    Ok(adj)
}

pub fn eval_expr(expr: &IrExpr, ctx: EvalCtx<'_>) -> Result<Value, RuntimeViolation> {
    eval_expr_inner(expr, ctx, None)
}

pub(super) fn eval_expr_inner(
    expr: &IrExpr,
    ctx: EvalCtx<'_>,
    cached_nav: Option<&[BitSet256]>,
) -> Result<Value, RuntimeViolation> {
    match expr {
        IrExpr::Const(v) => Ok(*v),
        IrExpr::Var(id) => Ok(ctx.state.vars[*id as usize]),
        IrExpr::PrimedVar(id) => {
            let ps = ctx.post_state.unwrap_or(ctx.state);
            Ok(ps.vars[*id as usize])
        }
        IrExpr::OldVar(id) => {
            let ov = ctx.old_vars.unwrap_or(&ctx.state.vars);
            Ok(ov[*id as usize])
        }
        IrExpr::QuantVar(name) => {
            for &(k, vid) in ctx.quant_bindings.iter().rev() {
                if k == name {
                    return Ok(Value::Enum(vid));
                }
            }
            Err(RuntimeViolation::AssertionFailed {
                context: format!("unbound quantifier variable '{name}'"),
            })
        }
        IrExpr::Local(idx) => ctx.locals.get(*idx as usize).copied().ok_or_else(|| {
            RuntimeViolation::AssertionFailed {
                context: format!("unbound local #{idx}"),
            }
        }),
        IrExpr::VisitCount(nid) => Ok(Value::Int(
            ctx.state.visit_counts.get(*nid as usize).copied().unwrap_or(0) as i64,
        )),
        IrExpr::SetOf(elems) => {
            let mut mask = BitSet256::EMPTY;
            for e in elems {
                match eval_expr_inner(e, ctx, cached_nav)? {
                    Value::Enum(vid) | Value::Region(vid) => mask.set(vid as u32),
                    _ => unreachable!("type-checked enum/region element in set literal"),
                }
            }
            Ok(Value::Set(mask))
        }
        IrExpr::MapLit { value_ty, entries } => {
            let mut packed = 0u64;
            for (k, e) in entries.iter().enumerate() {
                let v = eval_expr_inner(e, ctx, cached_nav)?;
                packed = ctx
                    .prog
                    .map_set(value_ty, packed, k as u16, v)
                    .ok_or_else(|| map_bounds_violation("<map literal>", value_ty, v))?;
            }
            Ok(Value::Map(packed))
        }
        IrExpr::Index {
            value_ty,
            map,
            key,
        } => match (
            eval_expr_inner(map, ctx, cached_nav)?,
            eval_expr_inner(key, ctx, cached_nav)?,
        ) {
            (Value::Map(packed), Value::Enum(k)) => Ok(ctx.prog.map_get(value_ty, packed, k)),
            _ => unreachable!("type-checked map index"),
        },
        IrExpr::MapUpdate {
            value_ty,
            map,
            key,
            value,
        } => match (
            eval_expr_inner(map, ctx, cached_nav)?,
            eval_expr_inner(key, ctx, cached_nav)?,
            eval_expr_inner(value, ctx, cached_nav)?,
        ) {
            (Value::Map(packed), Value::Enum(k), v) => ctx
                .prog
                .map_set(value_ty, packed, k, v)
                .map(Value::Map)
                .ok_or_else(|| map_bounds_violation("<map update>", value_ty, v)),
            _ => unreachable!("type-checked map update"),
        },
        IrExpr::Match {
            scrutinee,
            arms,
            default,
        } => {
            let s = eval_expr_inner(scrutinee, ctx, cached_nav)?;
            for (pat, body) in arms {
                if *pat == s {
                    return eval_expr_inner(body, ctx, cached_nav);
                }
            }
            match default {
                Some(d) => eval_expr_inner(d, ctx, cached_nav),
                None => Err(RuntimeViolation::AssertionFailed {
                    context: format!("non-exhaustive match on {s:?}"),
                }),
            }
        }
        IrExpr::Unary(op, inner) => {
            let v = eval_expr_inner(inner, ctx, cached_nav)?;
            match (op, v) {
                (UnaryOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
                (UnaryOp::Neg, Value::Int(n)) => n.checked_neg().map(Value::Int).ok_or_else(|| {
                    RuntimeViolation::BoundsOverflow {
                        var: "<expr>".into(),
                        detail: "integer negation overflow".into(),
                    }
                }),
                (UnaryOp::Abs, Value::Int(n)) => n.checked_abs().map(Value::Int).ok_or_else(|| {
                    RuntimeViolation::BoundsOverflow {
                        var: "<expr>".into(),
                        detail: "integer abs overflow (i64::MIN)".into(),
                    }
                }),
                _ => unreachable!("type-checked unary"),
            }
        }
        IrExpr::Binary(op, lhs, rhs) => {
            // Short-circuit boolean operators
            match op {
                BinaryOp::And => {
                    return Ok(Value::Bool(
                        expect_bool(eval_expr_inner(lhs, ctx, cached_nav)?)?
                            && expect_bool(eval_expr_inner(rhs, ctx, cached_nav)?)?,
                    ));
                }
                BinaryOp::Or => {
                    return Ok(Value::Bool(
                        expect_bool(eval_expr_inner(lhs, ctx, cached_nav)?)?
                            || expect_bool(eval_expr_inner(rhs, ctx, cached_nav)?)?,
                    ));
                }
                BinaryOp::Implies => {
                    return Ok(Value::Bool(
                        !expect_bool(eval_expr_inner(lhs, ctx, cached_nav)?)?
                            || expect_bool(eval_expr_inner(rhs, ctx, cached_nav)?)?,
                    ));
                }
                _ => {}
            }
            let l = eval_expr_inner(lhs, ctx, cached_nav)?;
            let r = eval_expr_inner(rhs, ctx, cached_nav)?;
            match (op, l, r) {
                (BinaryOp::Xor, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a ^ b)),
                (BinaryOp::Iff, Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a == b)),
                (BinaryOp::Eq, a, b) => Ok(Value::Bool(a == b)),
                (BinaryOp::Ne, a, b) => Ok(Value::Bool(a != b)),
                (BinaryOp::Lt, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a < b)),
                (BinaryOp::Le, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a <= b)),
                (BinaryOp::Gt, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a > b)),
                (BinaryOp::Ge, Value::Int(a), Value::Int(b)) => Ok(Value::Bool(a >= b)),
                (BinaryOp::Lt, Value::Enum(a), Value::Enum(b)) => Ok(Value::Bool(a < b)),
                (BinaryOp::Le, Value::Enum(a), Value::Enum(b)) => Ok(Value::Bool(a <= b)),
                (BinaryOp::Gt, Value::Enum(a), Value::Enum(b)) => Ok(Value::Bool(a > b)),
                (BinaryOp::Ge, Value::Enum(a), Value::Enum(b)) => Ok(Value::Bool(a >= b)),
                (BinaryOp::Add, Value::Int(a), Value::Int(b)) => {
                    jaquay_kernel::checked_add_bounded(a, b, i64::MIN, i64::MAX)
                        .map(Value::Int)
                        .ok_or_else(|| RuntimeViolation::BoundsOverflow {
                            var: "<expr>".into(),
                            detail: format!("addition overflow: {a} + {b}"),
                        })
                }
                (BinaryOp::Sub, Value::Int(a), Value::Int(b)) => {
                    jaquay_kernel::checked_sub_bounded(a, b, i64::MIN, i64::MAX)
                        .map(Value::Int)
                        .ok_or_else(|| RuntimeViolation::BoundsOverflow {
                            var: "<expr>".into(),
                            detail: format!("subtraction overflow: {a} - {b}"),
                        })
                }
                (BinaryOp::Mul, Value::Int(a), Value::Int(b)) => {
                    jaquay_kernel::checked_mul_bounded(a, b, i64::MIN, i64::MAX)
                        .map(Value::Int)
                        .ok_or_else(|| RuntimeViolation::BoundsOverflow {
                            var: "<expr>".into(),
                            detail: format!("multiplication overflow: {a} * {b}"),
                        })
                }
                (BinaryOp::Div, Value::Int(a), Value::Int(b)) => {
                    jaquay_kernel::checked_div_bounded(a, b, i64::MIN, i64::MAX)
                        .map(Value::Int)
                        .ok_or_else(|| RuntimeViolation::DivByZero {
                            detail: format!("invalid division: {a} / {b}"),
                        })
                }
                (BinaryOp::Rem, Value::Int(a), Value::Int(b)) => {
                    jaquay_kernel::checked_rem_bounded(a, b, i64::MIN, i64::MAX)
                        .map(Value::Int)
                        .ok_or_else(|| RuntimeViolation::DivByZero {
                            detail: format!("invalid remainder: {a} % {b}"),
                        })
                }
                (BinaryOp::SatAdd, Value::Int(a), Value::Int(b)) => {
                    Ok(Value::Int(v1::sat_add_bounded(a, b, i64::MIN, i64::MAX)))
                }
                (BinaryOp::SatSub, Value::Int(a), Value::Int(b)) => {
                    Ok(Value::Int(v1::sat_sub_bounded(a, b, i64::MIN, i64::MAX)))
                }
                (BinaryOp::In, Value::Enum(el), Value::Set(s))
                | (BinaryOp::In, Value::Region(el), Value::Set(s)) => {
                    Ok(Value::Bool(s.contains(el as u32)))
                }
                (BinaryOp::NotIn, Value::Enum(el), Value::Set(s))
                | (BinaryOp::NotIn, Value::Region(el), Value::Set(s)) => {
                    Ok(Value::Bool(!s.contains(el as u32)))
                }
                (BinaryOp::Subset, Value::Set(a), Value::Set(b)) => {
                    Ok(Value::Bool(a.is_subset_of(b)))
                }
                (BinaryOp::Union, Value::Set(a), Value::Set(b)) => {
                    Ok(Value::Set(a.union(b)))
                }
                (BinaryOp::Intersect, Value::Set(a), Value::Set(b)) => {
                    Ok(Value::Set(a.intersect(b)))
                }
                (BinaryOp::Diff, Value::Set(a), Value::Set(b)) => {
                    Ok(Value::Set(a.diff(b)))
                }
                _ => unreachable!("type-checked binary op"),
            }
        }
        IrExpr::At(r) => Ok(Value::Bool(current_region(ctx.prog, ctx.state) == Some(*r))),
        IrExpr::Adjacent(r1, r2) => {
            if let Some(adj) = cached_nav {
                Ok(Value::Bool(
                    adj.get(*r1 as usize)
                        .is_some_and(|row| row.contains(*r2 as u32)),
                ))
            } else {
                let adj = open_nav_adjacency(ctx.prog, ctx.state)?;
                Ok(Value::Bool(
                    adj.get(*r1 as usize)
                        .is_some_and(|row| row.contains(*r2 as u32)),
                ))
            }
        }
        IrExpr::Reachable(r1, r2) => {
            let reached = if let Some(adj) = cached_nav {
                nav_reachable_mask(*r1 as u32, adj)
            } else {
                let adj = open_nav_adjacency(ctx.prog, ctx.state)?;
                nav_reachable_mask(*r1 as u32, &adj)
            };
            Ok(Value::Bool(reached.contains(*r2 as u32)))
        }
        IrExpr::CanReach(r) => {
            let Some(cur) = current_region(ctx.prog, ctx.state) else {
                return Ok(Value::Bool(false));
            };
            let reached = if let Some(adj) = cached_nav {
                nav_reachable_mask(cur as u32, adj)
            } else {
                let adj = open_nav_adjacency(ctx.prog, ctx.state)?;
                nav_reachable_mask(cur as u32, &adj)
            };
            Ok(Value::Bool(reached.contains(*r as u32)))
        }
        IrExpr::Visited(nid) => Ok(Value::Bool(ctx.state.visited_nodes.contains(*nid as u32))),
        IrExpr::AtNode(nid) => Ok(Value::Bool(
            ctx.state.dialogue.as_ref().is_some_and(|d| d.node_id == *nid),
        )),
        IrExpr::InDialogue => Ok(Value::Bool(ctx.state.dialogue.is_some())),
        IrExpr::Enabled(aid) => {
            if ctx.state.dialogue.is_some() {
                return Ok(Value::Bool(false));
            }
            let act = &ctx.prog.actions[*aid as usize];
            if act.requires.is_empty() {
                let mut any = false;
                for_each_action_arg_tuple(ctx.prog, *aid, |_| {
                    any = true;
                    false
                });
                return Ok(Value::Bool(any));
            }
            let mut found = Ok(false);
            for_each_action_arg_tuple(ctx.prog, *aid, |args| {
                let actx = EvalCtx {
                    locals: args,
                    quant_bindings: &[],
                    ..ctx
                };
                for clause in &act.requires {
                    match eval_expr_inner(&clause.expr, actx, cached_nav).and_then(expect_bool) {
                        Ok(true) => continue,
                        Ok(false) => return true,
                        Err(e) => {
                            found = Err(e);
                            return false;
                        }
                    }
                }
                found = Ok(true);
                false
            });
            found.map(Value::Bool)
        }
        IrExpr::Min(a, b) => match (
            eval_expr_inner(a, ctx, cached_nav)?,
            eval_expr_inner(b, ctx, cached_nav)?,
        ) {
            (Value::Int(x), Value::Int(y)) => Ok(Value::Int(if x < y { x } else { y })),
            _ => unreachable!(),
        },
        IrExpr::Max(a, b) => match (
            eval_expr_inner(a, ctx, cached_nav)?,
            eval_expr_inner(b, ctx, cached_nav)?,
        ) {
            (Value::Int(x), Value::Int(y)) => Ok(Value::Int(if x > y { x } else { y })),
            _ => unreachable!(),
        },
        IrExpr::Clamp(x, lo, hi) => match (
            eval_expr_inner(x, ctx, cached_nav)?,
            eval_expr_inner(lo, ctx, cached_nav)?,
            eval_expr_inner(hi, ctx, cached_nav)?,
        ) {
            (Value::Int(vx), Value::Int(vlo), Value::Int(vhi)) => {
                Ok(Value::Int(v1::clamp_i64(vx, vlo, vhi)))
            }
            _ => unreachable!(),
        },
        IrExpr::Card(s) => match eval_expr_inner(s, ctx, cached_nav)? {
            Value::Set(mask) => Ok(Value::Int(mask.count_ones() as i64)),
            _ => unreachable!(),
        },
        IrExpr::IsEmpty(s) => match eval_expr_inner(s, ctx, cached_nav)? {
            Value::Set(mask) => Ok(Value::Bool(mask.is_empty())),
            Value::List { len, .. } => Ok(Value::Bool(len == 0)),
            _ => unreachable!(),
        },
        IrExpr::Quantifier {
            kind,
            var,
            enum_id,
            body,
        } => {
            let count = ctx.prog.enums[*enum_id as usize].variants.len();
            let mut acc_count: i64 = 0;
            let depth = ctx.quant_bindings.len();
            if depth < 8 {
                let mut stack_buf = [("", 0u16); 8];
                stack_buf[..depth].copy_from_slice(ctx.quant_bindings);
                for vid in 0..count {
                    stack_buf[depth] = (var.as_str(), vid as u16);
                    let qctx = EvalCtx {
                        quant_bindings: &stack_buf[..=depth],
                        ..ctx
                    };
                    let holds = expect_bool(eval_expr_inner(body, qctx, cached_nav)?)?;
                    match kind {
                        QuantKind::Forall if !holds => return Ok(Value::Bool(false)),
                        QuantKind::Exists if holds => return Ok(Value::Bool(true)),
                        QuantKind::Count if holds => acc_count += 1,
                        _ => {}
                    }
                }
            } else {
                let mut next_b = Vec::with_capacity(depth + 1);
                next_b.extend_from_slice(ctx.quant_bindings);
                next_b.push((var.as_str(), 0));
                for vid in 0..count {
                    next_b[depth].1 = vid as u16;
                    let qctx = EvalCtx {
                        quant_bindings: &next_b,
                        ..ctx
                    };
                    let holds = expect_bool(eval_expr_inner(body, qctx, cached_nav)?)?;
                    match kind {
                        QuantKind::Forall if !holds => return Ok(Value::Bool(false)),
                        QuantKind::Exists if holds => return Ok(Value::Bool(true)),
                        QuantKind::Count if holds => acc_count += 1,
                        _ => {}
                    }
                }
            }
            Ok(match kind {
                QuantKind::Forall => Value::Bool(true),
                QuantKind::Exists => Value::Bool(false),
                QuantKind::Count => Value::Int(acc_count),
            })
        }
        IrExpr::SetFilter {
            var,
            enum_id,
            set,
            pred,
        } => {
            let Value::Set(src_mask) = eval_expr_inner(set, ctx, cached_nav)? else {
                unreachable!("type-checked set in filter");
            };
            let count = ctx.prog.enums[*enum_id as usize].variants.len();
            let mut out_mask = BitSet256::EMPTY;
            let mut next_b = Vec::with_capacity(ctx.quant_bindings.len() + 1);
            next_b.extend_from_slice(ctx.quant_bindings);
            next_b.push((var.as_str(), 0));
            let depth = next_b.len() - 1;
            for vid in 0..count {
                if !src_mask.contains(vid as u32) {
                    continue;
                }
                next_b[depth].1 = vid as u16;
                let qctx = EvalCtx {
                    quant_bindings: &next_b,
                    ..ctx
                };
                if expect_bool(eval_expr_inner(pred, qctx, cached_nav)?)? {
                    out_mask.set(vid as u32);
                }
            }
            Ok(Value::Set(out_mask))
        }
        IrExpr::Sum {
            var,
            enum_id,
            set,
            body,
        } => {
            let src_mask = match set {
                Some(s) => match eval_expr_inner(s, ctx, cached_nav)? {
                    Value::Set(m) => Some(m),
                    _ => unreachable!("type-checked set in sum"),
                },
                None => None,
            };
            let count = ctx.prog.enums[*enum_id as usize].variants.len();
            let mut acc: i64 = 0;
            let mut next_b = Vec::with_capacity(ctx.quant_bindings.len() + 1);
            next_b.extend_from_slice(ctx.quant_bindings);
            next_b.push((var.as_str(), 0));
            let depth = next_b.len() - 1;
            for vid in 0..count {
                if let Some(m) = src_mask
                    && !m.contains(vid as u32)
                {
                    continue;
                }
                next_b[depth].1 = vid as u16;
                let qctx = EvalCtx {
                    quant_bindings: &next_b,
                    ..ctx
                };
                let Value::Int(v) = eval_expr_inner(body, qctx, cached_nav)? else {
                    unreachable!("type-checked int body in sum");
                };
                acc = jaquay_kernel::checked_add_bounded(acc, v, i64::MIN, i64::MAX).ok_or_else(
                    || RuntimeViolation::BoundsOverflow {
                        var: "<sum>".into(),
                        detail: format!("sum overflow: {acc} + {v}"),
                    },
                )?;
            }
            Ok(Value::Int(acc))
        }
        IrExpr::If {
            cond,
            then_br,
            else_br,
        } => {
            if expect_bool(eval_expr_inner(cond, ctx, cached_nav)?)? {
                eval_expr_inner(then_br, ctx, cached_nav)
            } else {
                eval_expr_inner(else_br, ctx, cached_nav)
            }
        }
        IrExpr::ListLit {
            elem_ty,
            max_len,
            elems,
        } => {
            if elems.len() > (*max_len as usize).min(MAX_LIST_LEN) {
                return Err(RuntimeViolation::BoundsOverflow {
                    var: "<list literal>".into(),
                    detail: format!("list literal length {} exceeds max_len {max_len}", elems.len()),
                });
            }
            let mut arr = [0u16; MAX_LIST_LEN];
            for (i, e) in elems.iter().enumerate() {
                let v = eval_expr_inner(e, ctx, cached_nav)?;
                arr[i] = ctx.prog.list_encode_elem(elem_ty, v).ok_or_else(|| {
                    RuntimeViolation::BoundsOverflow {
                        var: "<list literal>".into(),
                        detail: format!("list element {v:?} outside element type {elem_ty:?}"),
                    }
                })?;
            }
            Ok(Value::List {
                len: elems.len() as u8,
                elems: arr,
            })
        }
        IrExpr::ListLen(list) => match eval_expr_inner(list, ctx, cached_nav)? {
            Value::List { len, .. } => Ok(Value::Int(len as i64)),
            _ => unreachable!("type-checked list in len()"),
        },
        IrExpr::ListHead { elem_ty, list } => match eval_expr_inner(list, ctx, cached_nav)? {
            Value::List { len, elems } => {
                if len == 0 {
                    return Err(RuntimeViolation::BoundsOverflow {
                        var: "head()".into(),
                        detail: "head() called on empty list".into(),
                    });
                }
                Ok(ctx.prog.list_decode_elem(elem_ty, elems[0]))
            }
            _ => unreachable!("type-checked list in head()"),
        },
        IrExpr::ListLast { elem_ty, list } => match eval_expr_inner(list, ctx, cached_nav)? {
            Value::List { len, elems } => {
                if len == 0 {
                    return Err(RuntimeViolation::BoundsOverflow {
                        var: "last()".into(),
                        detail: "last() called on empty list".into(),
                    });
                }
                Ok(ctx.prog.list_decode_elem(elem_ty, elems[(len - 1) as usize]))
            }
            _ => unreachable!("type-checked list in last()"),
        },
        IrExpr::ListTail(list) => match eval_expr_inner(list, ctx, cached_nav)? {
            Value::List { len, elems } => {
                if len == 0 {
                    return Err(RuntimeViolation::BoundsOverflow {
                        var: "tail()".into(),
                        detail: "tail() called on empty list".into(),
                    });
                }
                let mut next = [0u16; MAX_LIST_LEN];
                let n = len as usize;
                next[..(n - 1)].copy_from_slice(&elems[1..n]);
                Ok(Value::List {
                    len: len - 1,
                    elems: next,
                })
            }
            _ => unreachable!("type-checked list in tail()"),
        },
        IrExpr::ListPop(list) => match eval_expr_inner(list, ctx, cached_nav)? {
            Value::List { len, mut elems } => {
                if len == 0 {
                    return Err(RuntimeViolation::BoundsOverflow {
                        var: "pop()".into(),
                        detail: "pop() called on empty list".into(),
                    });
                }
                elems[(len - 1) as usize] = 0;
                Ok(Value::List {
                    len: len - 1,
                    elems,
                })
            }
            _ => unreachable!("type-checked list in pop()"),
        },
        IrExpr::ListNth {
            elem_ty,
            list,
            index,
        } => {
            let Value::List { len, elems } = eval_expr_inner(list, ctx, cached_nav)? else {
                unreachable!("type-checked list in nth()");
            };
            let Value::Int(idx) = eval_expr_inner(index, ctx, cached_nav)? else {
                unreachable!("type-checked int index in nth()");
            };
            if idx < 0 || idx >= len as i64 {
                return Err(RuntimeViolation::BoundsOverflow {
                    var: "nth()".into(),
                    detail: format!("list index {idx} out of bounds for length {len}"),
                });
            }
            Ok(ctx.prog.list_decode_elem(elem_ty, elems[idx as usize]))
        }
        IrExpr::ListAppend {
            elem_ty,
            max_len,
            list,
            elem,
        } => {
            let Value::List { len, mut elems } = eval_expr_inner(list, ctx, cached_nav)? else {
                unreachable!("type-checked list in append()");
            };
            let v = eval_expr_inner(elem, ctx, cached_nav)?;
            if len >= *max_len || (len as usize) >= MAX_LIST_LEN {
                return Err(RuntimeViolation::BoundsOverflow {
                    var: "append()".into(),
                    detail: format!("append() on full list of length {len} (max_len {max_len})"),
                });
            }
            let raw = ctx.prog.list_encode_elem(elem_ty, v).ok_or_else(|| {
                RuntimeViolation::BoundsOverflow {
                    var: "append()".into(),
                    detail: format!("appended value {v:?} outside element type {elem_ty:?}"),
                }
            })?;
            elems[len as usize] = raw;
            Ok(Value::List {
                len: len + 1,
                elems,
            })
        }
        IrExpr::ListSlice { list, lo, hi } => {
            let Value::List { len, elems } = eval_expr_inner(list, ctx, cached_nav)? else {
                unreachable!("type-checked list in slice()");
            };
            let Value::Int(vlo) = eval_expr_inner(lo, ctx, cached_nav)? else {
                unreachable!("type-checked lo index in slice()");
            };
            let Value::Int(vhi) = eval_expr_inner(hi, ctx, cached_nav)? else {
                unreachable!("type-checked hi index in slice()");
            };
            if vlo < 0 || vhi < vlo || vhi > len as i64 {
                return Err(RuntimeViolation::BoundsOverflow {
                    var: "slice()".into(),
                    detail: format!("slice [{vlo}..{vhi}) out of bounds for length {len}"),
                });
            }
            let mut next = [0u16; MAX_LIST_LEN];
            let new_len = (vhi - vlo) as usize;
            for i in 0..new_len {
                next[i] = elems[vlo as usize + i];
            }
            Ok(Value::List {
                len: new_len as u8,
                elems: next,
            })
        }
        IrExpr::ListContains {
            elem_ty,
            list,
            elem,
        } => {
            let Value::List { len, elems } = eval_expr_inner(list, ctx, cached_nav)? else {
                unreachable!("type-checked list in contains()");
            };
            let target = eval_expr_inner(elem, ctx, cached_nav)?;
            let found = elems[..(len as usize).min(MAX_LIST_LEN)]
                .iter()
                .any(|&raw| ctx.prog.list_decode_elem(elem_ty, raw) == target);
            Ok(Value::Bool(found))
        }
    }
}
