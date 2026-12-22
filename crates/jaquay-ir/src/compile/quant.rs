//! Quantifier, filter, sum, fold, and choose_one lowering.

use super::*;
use crate::bitset::{BitSet256, MAX_BITSET_BITS};
use crate::ir_values::*;
use jaquay_lang::*;
use std::collections::BTreeSet;

pub(super) fn collect_quant_domain_idents(domain: &QuantDomain, out: &mut BTreeSet<String>) {
    match domain {
        QuantDomain::Expr(e) => collect_ast_idents(e, out),
        QuantDomain::IntRange { lo, hi } => {
            collect_ast_idents(lo, out);
            collect_ast_idents(hi, out);
        }
    }
}

pub(super) fn collect_quant_domain_calls(domain: &QuantDomain, out: &mut BTreeSet<String>) {
    match domain {
        QuantDomain::Expr(e) => collect_ast_calls(e, out),
        QuantDomain::IntRange { lo, hi } => {
            collect_ast_calls(lo, out);
            collect_ast_calls(hi, out);
        }
    }
}

pub(super) fn quant_domain_uses_old(domain: &QuantDomain) -> bool {
    match domain {
        QuantDomain::Expr(e) => ast_expr_uses_old(e),
        QuantDomain::IntRange { lo, hi } => ast_expr_uses_old(lo) || ast_expr_uses_old(hi),
    }
}

// --- Stage B Lowering: Generalized Quantifiers, `filter`, `sum`, `fold`, `choose_one` ---

pub(super) enum ResolvedDomain {
    Enum(u16),
    EnumSet(u16, IrExpr),
    Region,
    RegionSet(IrExpr),
    IntRange(i64, i64),
}

pub(super) fn resolve_quant_domain(
    sym: &SymTab,
    domain: &QuantDomain,
    ctx: ExprCtx<'_>,
) -> Result<ResolvedDomain, CompileError> {
    match domain {
        QuantDomain::IntRange { lo, hi } => {
            let lv = eval_const_int(sym, lo, "range quantifier lower bound")?;
            let hv = eval_const_int(sym, hi, "range quantifier upper bound")?;
            if hv >= lv && (hv as i128 - lv as i128 + 1) > 64 {
                return Err(CompileError::Check(format!(
                    "integer range domain `{lv}..{hv}` exceeds maximum width of 64 elements"
                )));
            }
            Ok(ResolvedDomain::IntRange(lv, hv))
        }
        QuantDomain::Expr(e) => {
            if let Expr::Ident(name) = e.as_ref() {
                if name == "Region" || name == "region" {
                    return Ok(ResolvedDomain::Region);
                }
                if let Some(&eid) = sym.enum_by_name.get(name) {
                    return Ok(ResolvedDomain::Enum(eid));
                }
            }
            let (ir_s, sty) = lower_expr(sym, e, ctx)?;
            match sty {
                IrType::Set(eid) => Ok(ResolvedDomain::EnumSet(eid, ir_s)),
                IrType::RegionSet => Ok(ResolvedDomain::RegionSet(ir_s)),
                other => Err(CompileError::Check(format!(
                    "quantifier/comprehension domain must be an enum, `Region`, `lo..hi`, or set expression, got {other:?}"
                ))),
            }
        }
    }
}

pub(super) fn lower_quantifier_expr(
    sym: &SymTab,
    kind: QuantKind,
    var: &str,
    domain: &QuantDomain,
    body: &Expr,
    ctx: ExprCtx<'_>,
) -> Result<(IrExpr, IrType), CompileError> {
    let res_ty = match kind {
        QuantKind::Forall | QuantKind::Exists => IrType::Bool,
        QuantKind::Count => IrType::IntRange {
            lo: 0,
            hi: MAX_BITSET_BITS as i64,
        },
    };
    match resolve_quant_domain(sym, domain, ctx)? {
        ResolvedDomain::Enum(eid) => {
            let mut next_env: Vec<(&str, u16)> = ctx.quant_env.to_vec();
            next_env.push((var, eid));
            let qctx = ExprCtx {
                quant_env: &next_env,
                ..ctx
            };
            let (ir_body, bty) = lower_expr(sym, body, qctx)?;
            if bty != IrType::Bool {
                return Err(CompileError::Check("quantifier body must have type bool".into()));
            }
            Ok((
                IrExpr::Quantifier {
                    kind,
                    var: var.to_string(),
                    enum_id: eid,
                    body: Box::new(ir_body),
                },
                res_ty,
            ))
        }
        ResolvedDomain::EnumSet(eid, set_ir) => {
            let mut next_env: Vec<(&str, u16)> = ctx.quant_env.to_vec();
            next_env.push((var, eid));
            let qctx = ExprCtx {
                quant_env: &next_env,
                ..ctx
            };
            let (ir_body, bty) = lower_expr(sym, body, qctx)?;
            if bty != IrType::Bool {
                return Err(CompileError::Check("quantifier body must have type bool".into()));
            }
            let in_set = IrExpr::Binary(
                BinaryOp::In,
                Box::new(IrExpr::QuantVar(var.to_string())),
                Box::new(set_ir),
            );
            let guarded = match kind {
                QuantKind::Forall => {
                    IrExpr::Binary(BinaryOp::Implies, Box::new(in_set), Box::new(ir_body))
                }
                QuantKind::Exists | QuantKind::Count => {
                    IrExpr::Binary(BinaryOp::And, Box::new(in_set), Box::new(ir_body))
                }
            };
            Ok((
                IrExpr::Quantifier {
                    kind,
                    var: var.to_string(),
                    enum_id: eid,
                    body: Box::new(guarded),
                },
                res_ty,
            ))
        }
        ResolvedDomain::Region => {
            let elems: Vec<(IrExpr, IrType)> = (0..sym.regions.len())
                .map(|r| (IrExpr::Const(Value::Region(r as u16)), IrType::Region))
                .collect();
            unroll_quantifier(sym, kind, var, &elems, None, body, ctx, res_ty)
        }
        ResolvedDomain::RegionSet(set_ir) => {
            let elems: Vec<(IrExpr, IrType)> = (0..sym.regions.len())
                .map(|r| (IrExpr::Const(Value::Region(r as u16)), IrType::Region))
                .collect();
            unroll_quantifier(sym, kind, var, &elems, Some(&set_ir), body, ctx, res_ty)
        }
        ResolvedDomain::IntRange(lo, hi) => {
            let elems: Vec<(IrExpr, IrType)> = if lo <= hi {
                (lo..=hi)
                    .map(|i| (IrExpr::Const(Value::Int(i)), IrType::IntRange { lo: i, hi: i }))
                    .collect()
            } else {
                Vec::new()
            };
            unroll_quantifier(sym, kind, var, &elems, None, body, ctx, res_ty)
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn unroll_quantifier(
    sym: &SymTab,
    kind: QuantKind,
    var: &str,
    elems: &[(IrExpr, IrType)],
    set_guard: Option<&IrExpr>,
    body: &Expr,
    ctx: ExprCtx<'_>,
    res_ty: IrType,
) -> Result<(IrExpr, IrType), CompileError> {
    if elems.is_empty() {
        let empty = match kind {
            QuantKind::Forall => IrExpr::Const(Value::Bool(true)),
            QuantKind::Exists => IrExpr::Const(Value::Bool(false)),
            QuantKind::Count => IrExpr::Const(Value::Int(0)),
        };
        return Ok((empty, res_ty));
    }
    let mut acc: Option<IrExpr> = None;
    for (el_ir, el_ty) in elems {
        let mut next_lets = ctx.let_env.to_vec();
        next_lets.push((var.to_string(), el_ir.clone(), el_ty.clone()));
        let ictx = ExprCtx {
            let_env: &next_lets,
            ..ctx
        };
        let (ir_b, bty) = lower_expr(sym, body, ictx)?;
        if bty != IrType::Bool {
            return Err(CompileError::Check("quantifier body must have type bool".into()));
        }
        let term = if let Some(sg) = set_guard {
            let in_s = IrExpr::Binary(BinaryOp::In, Box::new(el_ir.clone()), Box::new(sg.clone()));
            match kind {
                QuantKind::Forall => {
                    IrExpr::Binary(BinaryOp::Implies, Box::new(in_s), Box::new(ir_b))
                }
                QuantKind::Exists | QuantKind::Count => {
                    IrExpr::Binary(BinaryOp::And, Box::new(in_s), Box::new(ir_b))
                }
            }
        } else {
            ir_b
        };
        let step_val = match kind {
            QuantKind::Count => IrExpr::If {
                cond: Box::new(term),
                then_br: Box::new(IrExpr::Const(Value::Int(1))),
                else_br: Box::new(IrExpr::Const(Value::Int(0))),
            },
            _ => term,
        };
        acc = Some(match acc {
            None => step_val,
            Some(prev) => match kind {
                QuantKind::Forall => {
                    IrExpr::Binary(BinaryOp::And, Box::new(prev), Box::new(step_val))
                }
                QuantKind::Exists => {
                    IrExpr::Binary(BinaryOp::Or, Box::new(prev), Box::new(step_val))
                }
                QuantKind::Count => {
                    IrExpr::Binary(BinaryOp::Add, Box::new(prev), Box::new(step_val))
                }
            },
        });
    }
    Ok((acc.unwrap(), res_ty))
}

pub(super) fn lower_set_filter(
    sym: &SymTab,
    set: &Expr,
    var: &str,
    pred: &Expr,
    ctx: ExprCtx<'_>,
) -> Result<(IrExpr, IrType), CompileError> {
    let (set_ir, sty) = lower_expr(sym, set, ctx)?;
    match sty {
        IrType::Set(eid) => {
            let mut next_env: Vec<(&str, u16)> = ctx.quant_env.to_vec();
            next_env.push((var, eid));
            let qctx = ExprCtx {
                quant_env: &next_env,
                ..ctx
            };
            let (pred_ir, pty) = lower_expr(sym, pred, qctx)?;
            if pty != IrType::Bool {
                return Err(CompileError::Check("filter() predicate must have type bool".into()));
            }
            Ok((
                IrExpr::SetFilter {
                    var: var.to_string(),
                    enum_id: eid,
                    set: Box::new(set_ir),
                    pred: Box::new(pred_ir),
                },
                IrType::Set(eid),
            ))
        }
        IrType::RegionSet => {
            let mut acc = IrExpr::Const(Value::Set(BitSet256::EMPTY));
            for r in 0..sym.regions.len() {
                let r_const = IrExpr::Const(Value::Region(r as u16));
                let mut next_lets = ctx.let_env.to_vec();
                next_lets.push((var.to_string(), r_const.clone(), IrType::Region));
                let ictx = ExprCtx {
                    let_env: &next_lets,
                    ..ctx
                };
                let (pred_ir, pty) = lower_expr(sym, pred, ictx)?;
                if pty != IrType::Bool {
                    return Err(CompileError::Check(
                        "filter() predicate must have type bool".into(),
                    ));
                }
                let in_s = IrExpr::Binary(
                    BinaryOp::In,
                    Box::new(r_const),
                    Box::new(set_ir.clone()),
                );
                let keep = IrExpr::Binary(BinaryOp::And, Box::new(in_s), Box::new(pred_ir));
                let bit_set = IrExpr::Const(Value::Set(BitSet256::singleton(r as u32)));
                let added = IrExpr::If {
                    cond: Box::new(keep),
                    then_br: Box::new(bit_set),
                    else_br: Box::new(IrExpr::Const(Value::Set(BitSet256::EMPTY))),
                };
                acc = IrExpr::Binary(BinaryOp::Union, Box::new(acc), Box::new(added));
            }
            Ok((acc, IrType::RegionSet))
        }
        other => Err(CompileError::Check(format!(
            "filter() expects set<Enum> or set<Region>, got {other:?}"
        ))),
    }
}

pub(super) fn lower_sum_expr(
    sym: &SymTab,
    domain: &QuantDomain,
    var: &str,
    body: &Expr,
    ctx: ExprCtx<'_>,
) -> Result<(IrExpr, IrType), CompileError> {
    let int_ty = IrType::IntRange {
        lo: i64::MIN,
        hi: i64::MAX,
    };
    match resolve_quant_domain(sym, domain, ctx)? {
        ResolvedDomain::Enum(eid) => {
            let mut next_env: Vec<(&str, u16)> = ctx.quant_env.to_vec();
            next_env.push((var, eid));
            let qctx = ExprCtx {
                quant_env: &next_env,
                ..ctx
            };
            let (ir_body, bty) = lower_expr(sym, body, qctx)?;
            if !is_int_type(&bty) {
                return Err(CompileError::Check("sum() body must have integer type".into()));
            }
            Ok((
                IrExpr::Sum {
                    var: var.to_string(),
                    enum_id: eid,
                    set: None,
                    body: Box::new(ir_body),
                },
                int_ty,
            ))
        }
        ResolvedDomain::EnumSet(eid, set_ir) => {
            let mut next_env: Vec<(&str, u16)> = ctx.quant_env.to_vec();
            next_env.push((var, eid));
            let qctx = ExprCtx {
                quant_env: &next_env,
                ..ctx
            };
            let (ir_body, bty) = lower_expr(sym, body, qctx)?;
            if !is_int_type(&bty) {
                return Err(CompileError::Check("sum() body must have integer type".into()));
            }
            Ok((
                IrExpr::Sum {
                    var: var.to_string(),
                    enum_id: eid,
                    set: Some(Box::new(set_ir)),
                    body: Box::new(ir_body),
                },
                int_ty,
            ))
        }
        ResolvedDomain::Region => {
            let elems: Vec<(IrExpr, IrType)> = (0..sym.regions.len())
                .map(|r| (IrExpr::Const(Value::Region(r as u16)), IrType::Region))
                .collect();
            unroll_sum(sym, var, &elems, None, body, ctx, int_ty)
        }
        ResolvedDomain::RegionSet(set_ir) => {
            let elems: Vec<(IrExpr, IrType)> = (0..sym.regions.len())
                .map(|r| (IrExpr::Const(Value::Region(r as u16)), IrType::Region))
                .collect();
            unroll_sum(sym, var, &elems, Some(&set_ir), body, ctx, int_ty)
        }
        ResolvedDomain::IntRange(lo, hi) => {
            let elems: Vec<(IrExpr, IrType)> = if lo <= hi {
                (lo..=hi)
                    .map(|i| (IrExpr::Const(Value::Int(i)), IrType::IntRange { lo: i, hi: i }))
                    .collect()
            } else {
                Vec::new()
            };
            unroll_sum(sym, var, &elems, None, body, ctx, int_ty)
        }
    }
}

pub(super) fn unroll_sum(
    sym: &SymTab,
    var: &str,
    elems: &[(IrExpr, IrType)],
    set_guard: Option<&IrExpr>,
    body: &Expr,
    ctx: ExprCtx<'_>,
    int_ty: IrType,
) -> Result<(IrExpr, IrType), CompileError> {
    if elems.is_empty() {
        return Ok((IrExpr::Const(Value::Int(0)), int_ty));
    }
    let mut acc: Option<IrExpr> = None;
    for (el_ir, el_ty) in elems {
        let mut next_lets = ctx.let_env.to_vec();
        next_lets.push((var.to_string(), el_ir.clone(), el_ty.clone()));
        let ictx = ExprCtx {
            let_env: &next_lets,
            ..ctx
        };
        let (ir_b, bty) = lower_expr(sym, body, ictx)?;
        if !is_int_type(&bty) {
            return Err(CompileError::Check("sum() body must have integer type".into()));
        }
        let term = if let Some(sg) = set_guard {
            let in_s = IrExpr::Binary(BinaryOp::In, Box::new(el_ir.clone()), Box::new(sg.clone()));
            IrExpr::If {
                cond: Box::new(in_s),
                then_br: Box::new(ir_b),
                else_br: Box::new(IrExpr::Const(Value::Int(0))),
            }
        } else {
            ir_b
        };
        acc = Some(match acc {
            None => term,
            Some(prev) => IrExpr::Binary(BinaryOp::Add, Box::new(prev), Box::new(term)),
        });
    }
    Ok((acc.unwrap(), int_ty))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_fold_expr(
    sym: &SymTab,
    domain: &QuantDomain,
    init: &Expr,
    acc_var: &str,
    elem_var: &str,
    body: &Expr,
    ctx: ExprCtx<'_>,
    hint: Option<&IrType>,
) -> Result<(IrExpr, IrType), CompileError> {
    let resolved = resolve_quant_domain(sym, domain, ctx)?;
    let (elems, set_guard): (Vec<(IrExpr, IrType)>, Option<IrExpr>) = match resolved {
        ResolvedDomain::Enum(eid) => {
            if sym.enums[eid as usize].symmetric {
                return Err(CompileError::Check(format!(
                    "fold() over symmetric enum '{}' is forbidden (order-sensitive fold breaks permutation invariance; Hard-Core Invariant I-Q2)",
                    sym.enums[eid as usize].name
                )));
            }
            let es = (0..sym.enums[eid as usize].variants.len())
                .map(|v| (IrExpr::Const(Value::Enum(v as u16)), IrType::Enum(eid)))
                .collect();
            (es, None)
        }
        ResolvedDomain::EnumSet(eid, set_ir) => {
            if sym.enums[eid as usize].symmetric {
                return Err(CompileError::Check(format!(
                    "fold() over symmetric set<{}> is forbidden (order-sensitive fold breaks permutation invariance; Hard-Core Invariant I-Q2)",
                    sym.enums[eid as usize].name
                )));
            }
            let es = (0..sym.enums[eid as usize].variants.len())
                .map(|v| (IrExpr::Const(Value::Enum(v as u16)), IrType::Enum(eid)))
                .collect();
            (es, Some(set_ir))
        }
        ResolvedDomain::Region => {
            let es = (0..sym.regions.len())
                .map(|r| (IrExpr::Const(Value::Region(r as u16)), IrType::Region))
                .collect();
            (es, None)
        }
        ResolvedDomain::RegionSet(set_ir) => {
            let es = (0..sym.regions.len())
                .map(|r| (IrExpr::Const(Value::Region(r as u16)), IrType::Region))
                .collect();
            (es, Some(set_ir))
        }
        ResolvedDomain::IntRange(lo, hi) => {
            let es = if lo <= hi {
                (lo..=hi)
                    .map(|i| (IrExpr::Const(Value::Int(i)), IrType::IntRange { lo: i, hi: i }))
                    .collect()
            } else {
                Vec::new()
            };
            (es, None)
        }
    };
    let (mut acc_ir, acc_ty) = lower_expr_hint(sym, init, ctx, hint)?;
    for (el_ir, el_ty) in elems {
        let mut next_lets = ctx.let_env.to_vec();
        next_lets.push((acc_var.to_string(), acc_ir.clone(), acc_ty.clone()));
        next_lets.push((elem_var.to_string(), el_ir.clone(), el_ty));
        let ictx = ExprCtx {
            let_env: &next_lets,
            ..ctx
        };
        let (step_ir, sty) = lower_expr_hint(sym, body, ictx, Some(&acc_ty))?;
        if !types_compatible(&acc_ty, &sty) {
            return Err(CompileError::Check(format!(
                "fold() body has type {sty:?}, expected accumulator type {acc_ty:?}"
            )));
        }
        acc_ir = if let Some(sg) = &set_guard {
            let in_s = IrExpr::Binary(BinaryOp::In, Box::new(el_ir), Box::new(sg.clone()));
            IrExpr::If {
                cond: Box::new(in_s),
                then_br: Box::new(step_ir),
                else_br: Box::new(acc_ir),
            }
        } else {
            step_ir
        };
    }
    Ok((acc_ir, acc_ty))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_choose_one_expr(
    sym: &SymTab,
    domain: &QuantDomain,
    var: &str,
    pred: &Expr,
    default: &Expr,
    ctx: ExprCtx<'_>,
    hint: Option<&IrType>,
) -> Result<(IrExpr, IrType), CompileError> {
    let resolved = resolve_quant_domain(sym, domain, ctx)?;
    let (elems, elem_ty, set_guard): (Vec<(IrExpr, IrType)>, IrType, Option<IrExpr>) =
        match resolved {
            ResolvedDomain::Enum(eid) => {
                if sym.enums[eid as usize].symmetric {
                    return Err(CompileError::Check(format!(
                        "choose_one() over symmetric enum '{}' is forbidden (lowest-index choice breaks permutation invariance; Hard-Core Invariant I-Q2)",
                        sym.enums[eid as usize].name
                    )));
                }
                let ty = IrType::Enum(eid);
                let es = (0..sym.enums[eid as usize].variants.len())
                    .map(|v| (IrExpr::Const(Value::Enum(v as u16)), ty.clone()))
                    .collect();
                (es, ty, None)
            }
            ResolvedDomain::EnumSet(eid, set_ir) => {
                if sym.enums[eid as usize].symmetric {
                    return Err(CompileError::Check(format!(
                        "choose_one() over symmetric set<{}> is forbidden (lowest-index choice breaks permutation invariance; Hard-Core Invariant I-Q2)",
                        sym.enums[eid as usize].name
                    )));
                }
                let ty = IrType::Enum(eid);
                let es = (0..sym.enums[eid as usize].variants.len())
                    .map(|v| (IrExpr::Const(Value::Enum(v as u16)), ty.clone()))
                    .collect();
                (es, ty, Some(set_ir))
            }
            ResolvedDomain::Region => {
                let es = (0..sym.regions.len())
                    .map(|r| (IrExpr::Const(Value::Region(r as u16)), IrType::Region))
                    .collect();
                (es, IrType::Region, None)
            }
            ResolvedDomain::RegionSet(set_ir) => {
                let es = (0..sym.regions.len())
                    .map(|r| (IrExpr::Const(Value::Region(r as u16)), IrType::Region))
                    .collect();
                (es, IrType::Region, Some(set_ir))
            }
            ResolvedDomain::IntRange(lo, hi) => {
                let ty = IrType::IntRange { lo, hi: hi.max(lo) };
                let es = if lo <= hi {
                    (lo..=hi)
                        .map(|i| (IrExpr::Const(Value::Int(i)), IrType::IntRange { lo: i, hi: i }))
                        .collect()
                } else {
                    Vec::new()
                };
                (es, ty, None)
            }
        };
    let (mut acc, dty) = lower_expr_hint(sym, default, ctx, hint.or(Some(&elem_ty)))?;
    if !types_compatible(&elem_ty, &dty) {
        return Err(CompileError::Check(format!(
            "choose_one() default has type {dty:?}, expected domain element type {elem_ty:?}"
        )));
    }
    // Fold right-to-left so the lowest-index matching element wins deterministically!
    for (el_ir, el_ty) in elems.into_iter().rev() {
        let mut next_lets = ctx.let_env.to_vec();
        next_lets.push((var.to_string(), el_ir.clone(), el_ty));
        let ictx = ExprCtx {
            let_env: &next_lets,
            ..ctx
        };
        let (p_ir, pty) = lower_expr(sym, pred, ictx)?;
        if pty != IrType::Bool {
            return Err(CompileError::Check(
                "choose_one() predicate must have type bool".into(),
            ));
        }
        let cond = if let Some(sg) = &set_guard {
            let in_s = IrExpr::Binary(BinaryOp::In, Box::new(el_ir.clone()), Box::new(sg.clone()));
            IrExpr::Binary(BinaryOp::And, Box::new(in_s), Box::new(p_ir))
        } else {
            p_ir
        };
        acc = IrExpr::If {
            cond: Box::new(cond),
            then_br: Box::new(el_ir),
            else_br: Box::new(acc),
        };
    }
    Ok((acc, elem_ty))
}
