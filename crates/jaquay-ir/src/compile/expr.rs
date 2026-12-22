//! Expression, match, and built-in call lowering.

use super::*;
use crate::bitset::{BitSet256, MAX_BITSET_BITS};
use crate::ir_values::*;
use jaquay_lang::*;

pub(super) fn lower_expr(
    sym: &SymTab,
    expr: &Expr,
    ctx: ExprCtx<'_>,
) -> Result<(IrExpr, IrType), CompileError> {
    lower_expr_hint(sym, expr, ctx, None)
}

/// Lowers `expr`; `hint` is the expected type (needed to pack map literals).
pub(super) fn lower_expr_hint(
    sym: &SymTab,
    expr: &Expr,
    ctx: ExprCtx<'_>,
    hint: Option<&IrType>,
) -> Result<(IrExpr, IrType), CompileError> {
    let n = sym.expr_nodes.get() + 1;
    if n > MAX_EXPR_NODES {
        return Err(CompileError::Check(format!(
            "expression expansion exceeded safety cap ({MAX_EXPR_NODES} nodes)"
        )));
    }
    sym.expr_nodes.set(n);
    match expr {
        Expr::Bool(b) => Ok((IrExpr::Const(Value::Bool(*b)), IrType::Bool)),
        Expr::Int(n) => Ok((
            IrExpr::Const(Value::Int(*n)),
            IrType::IntRange { lo: *n, hi: *n },
        )),
        Expr::Ident(name) => {
            if name == "in_dialogue" {
                return Ok((IrExpr::InDialogue, IrType::Bool));
            }
            for &(qv, eid) in ctx.quant_env.iter().rev() {
                if qv == name {
                    return Ok((IrExpr::QuantVar(name.clone()), IrType::Enum(eid)));
                }
            }
            for (lname, lexpr, lty) in ctx.let_env.iter().rev() {
                if lname == name {
                    return Ok((lexpr.clone(), lty.clone()));
                }
            }
            for (idx, (lname, lty)) in ctx.locals.iter().enumerate().rev() {
                if lname == name {
                    return Ok((IrExpr::Local(idx as u16), lty.clone()));
                }
            }
            if let Some(&(val, ref ty)) = sym.consts.get(name) {
                return Ok((IrExpr::Const(val), ty.clone()));
            }
            if let Some(&tid) = sym.tag_by_name.get(name) {
                if let Some(deps) = sym.tag_transitive_deps.get(tid as usize) {
                    let mut refs = sym.active_tag_refs.borrow_mut();
                    for &d in deps {
                        refs.insert(d);
                    }
                }
                let tag_expr = sym.tags[tid as usize].expr.clone();
                let added = tag_expr.node_count();
                let total = sym.expr_nodes.get().saturating_add(added);
                if total > MAX_EXPR_NODES {
                    return Err(CompileError::Check(format!(
                        "expression expansion exceeded safety cap ({MAX_EXPR_NODES} nodes) while expanding tag '{name}'"
                    )));
                }
                sym.expr_nodes.set(total);
                return Ok((tag_expr, IrType::Bool));
            }
            if let Some(&vid) = sym.var_by_name.get(name) {
                return Ok((IrExpr::Var(vid), sym.vars[vid as usize].ty.clone()));
            }
            if let Some(&rid) = sym.region_by_name.get(name) {
                return Ok((IrExpr::Const(Value::Region(rid)), IrType::Region));
            }
            if let Some(&(eid, vid)) = sym.variants.get(name) {
                if sym.enums[eid as usize].symmetric {
                    return Err(CompileError::Check(format!(
                        "cannot reference named variant '{name}' of symmetric enum '{}': use quantifiers, sample/choose, or set/map operations instead",
                        sym.enums[eid as usize].name
                    )));
                }
                return Ok((IrExpr::Const(Value::Enum(vid)), IrType::Enum(eid)));
            }
            Err(CompileError::Check(format!("unknown identifier '{name}'")))
        }
        Expr::PrimedIdent(name) => {
            if !ctx.allow_primed {
                return Err(CompileError::Check(format!(
                    "primed variable '{name}'' is only allowed in transition_invariant or ensures"
                )));
            }
            if sym.tag_by_name.contains_key(name) {
                return Err(CompileError::Check(format!(
                    "cannot prime tag '{name}' (tags are single-state predicates; prime state variables directly)"
                )));
            }
            let v = sym.lookup_var(name)?;
            Ok((IrExpr::PrimedVar(v.id), v.ty.clone()))
        }
        Expr::OldIdent(name) => {
            if !ctx.allow_old {
                return Err(CompileError::Check(format!(
                    "old({name}) is only allowed inside ensures contracts"
                )));
            }
            if sym.tag_by_name.contains_key(name) {
                return Err(CompileError::Check(format!(
                    "cannot wrap tag '{name}' in old(...) (use old(<state_var>) directly)"
                )));
            }
            let v = sym.lookup_var(name)?;
            Ok((IrExpr::OldVar(v.id), v.ty.clone()))
        }
        Expr::SetLit(elems) => {
            if elems.is_empty() {
                if let Some(IrType::Set(eid)) = hint {
                    return Ok((IrExpr::Const(Value::Set(BitSet256::EMPTY)), IrType::Set(*eid)));
                }
                if matches!(hint, Some(IrType::RegionSet)) {
                    return Ok((IrExpr::Const(Value::Set(BitSet256::EMPTY)), IrType::RegionSet));
                }
                return Err(CompileError::Check(
                    "empty set literal `{}` inside expressions currently requires a typed variable or non-empty literal".into(),
                ));
            }
            let mut set_kind: Option<IrType> = None;
            let mut ir_elems = Vec::with_capacity(elems.len());
            let mut all_const = true;
            let mut mask = BitSet256::EMPTY;
            for el in elems {
                let (ie, ty) = lower_expr(sym, &Expr::Ident(el.clone()), ctx).map_err(|_| {
                    CompileError::Check(format!(
                        "unknown enum variant, region, or local '{el}' in set literal"
                    ))
                })?;
                let elem_set_ty = match ty {
                    IrType::Enum(eid) => IrType::Set(eid),
                    IrType::Region => IrType::RegionSet,
                    _ => {
                        return Err(CompileError::Check(format!(
                            "set literal element '{el}' must have an enum or region type"
                        )));
                    }
                };
                match &set_kind {
                    None => set_kind = Some(elem_set_ty),
                    Some(prev) if *prev != elem_set_ty => {
                        return Err(CompileError::Check(format!(
                            "mixed element types inside set literal: '{el}'"
                        )));
                    }
                    _ => {}
                }
                match ie {
                    IrExpr::Const(Value::Enum(vid)) | IrExpr::Const(Value::Region(vid)) => {
                        mask.set(vid as u32);
                    }
                    _ => {
                        all_const = false;
                    }
                }
                ir_elems.push(ie);
            }
            let out_ty = set_kind.expect("non-empty set literal");
            if all_const {
                Ok((IrExpr::Const(Value::Set(mask)), out_ty))
            } else {
                Ok((IrExpr::SetOf(ir_elems), out_ty))
            }
        }
        Expr::Unary(op, inner) => {
            let (ie, ty) = lower_expr(sym, inner, ctx)?;
            match op {
                UnaryOp::Not => {
                    if ty != IrType::Bool {
                        return Err(CompileError::Check("unary `!` requires bool".into()));
                    }
                    Ok((IrExpr::Unary(UnaryOp::Not, Box::new(ie)), IrType::Bool))
                }
                UnaryOp::Neg => {
                    if !is_int_type(&ty) {
                        return Err(CompileError::Check("unary `-` requires integer".into()));
                    }
                    Ok((
                        IrExpr::Unary(UnaryOp::Neg, Box::new(ie)),
                        IrType::IntRange {
                            lo: i64::MIN,
                            hi: i64::MAX,
                        },
                    ))
                }
                UnaryOp::Abs => {
                    if !is_int_type(&ty) {
                        return Err(CompileError::Check("`abs` requires integer".into()));
                    }
                    Ok((
                        IrExpr::Unary(UnaryOp::Abs, Box::new(ie)),
                        IrType::IntRange {
                            lo: 0,
                            hi: i64::MAX,
                        },
                    ))
                }
            }
        }
        Expr::Binary(op, lhs, rhs) => {
            if matches!(op, BinaryOp::Eq | BinaryOp::Ne)
                && (is_record_expr(sym, lhs, ctx) || is_record_expr(sym, rhs, ctx))
            {
                let (lrec, lfields, rrec, rfields) = if is_record_expr(sym, lhs, ctx) {
                    let (lr, lf) = lower_record_expr(sym, lhs, ctx, None)?;
                    let (rr, rf) = lower_record_expr(sym, rhs, ctx, Some(&lr))?;
                    (lr, lf, rr, rf)
                } else {
                    let (rr, rf) = lower_record_expr(sym, rhs, ctx, None)?;
                    let (lr, lf) = lower_record_expr(sym, lhs, ctx, Some(&rr))?;
                    (lr, lf, rr, rf)
                };
                if lrec != rrec {
                    return Err(CompileError::Check(format!(
                        "cannot compare record '{lrec}' with record '{rrec}'"
                    )));
                }
                let cmp_op = *op;
                let combine_op = if cmp_op == BinaryOp::Eq {
                    BinaryOp::And
                } else {
                    BinaryOp::Or
                };
                let mut iter = lfields.into_iter().zip(rfields).map(|((_, le, _), (_, re, _))| {
                    IrExpr::Binary(cmp_op, Box::new(le), Box::new(re))
                });
                let first = iter.next().unwrap_or(IrExpr::Const(Value::Bool(cmp_op == BinaryOp::Eq)));
                let combined = iter.fold(first, |acc, next| {
                    IrExpr::Binary(combine_op, Box::new(acc), Box::new(next))
                });
                return Ok((combined, IrType::Bool));
            }
            // Lower a non-literal side first so a map or list literal on the other side gets a type.
            let is_lit = |e: &Expr| matches!(e, Expr::MapLit(_) | Expr::ListLit(_));
            let (l, lt, r, rt) = if is_lit(lhs) && !is_lit(rhs) {
                let (r, rt) = lower_expr(sym, rhs, ctx)?;
                let (l, lt) = lower_expr_hint(sym, lhs, ctx, Some(&rt))?;
                (l, lt, r, rt)
            } else {
                let (l, lt) = lower_expr(sym, lhs, ctx)?;
                let (r, rt) = lower_expr_hint(sym, rhs, ctx, Some(&lt))?;
                (l, lt, r, rt)
            };
            let res_ty = match op {
                BinaryOp::And | BinaryOp::Or | BinaryOp::Xor | BinaryOp::Implies | BinaryOp::Iff => {
                    if lt != IrType::Bool || rt != IrType::Bool {
                        return Err(CompileError::Check(format!(
                            "boolean operator {op:?} requires bool operands"
                        )));
                    }
                    IrType::Bool
                }
                BinaryOp::Eq | BinaryOp::Ne => {
                    if !types_compatible(&lt, &rt) {
                        return Err(CompileError::Check(format!(
                            "cannot compare {lt:?} with {rt:?}"
                        )));
                    }
                    IrType::Bool
                }
                BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                    let ordered_enums = match (&lt, &rt) {
                        (IrType::Enum(e1), IrType::Enum(e2)) if e1 == e2 => {
                            if sym.enums[*e1 as usize].symmetric {
                                return Err(CompileError::Check(format!(
                                    "ordering operator {op:?} is not allowed on symmetric enum '{}'",
                                    sym.enums[*e1 as usize].name
                                )));
                            }
                            true
                        }
                        _ => false,
                    };
                    if !ordered_enums && (!is_int_type(&lt) || !is_int_type(&rt)) {
                        return Err(CompileError::Check(format!(
                            "ordering operator {op:?} requires integer or matching ordered enum operands"
                        )));
                    }
                    IrType::Bool
                }
                BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Rem
                | BinaryOp::SatAdd
                | BinaryOp::SatSub => {
                    if !is_int_type(&lt) || !is_int_type(&rt) {
                        return Err(CompileError::Check(format!(
                            "arithmetic operator {op:?} requires integer operands"
                        )));
                    }
                    IrType::IntRange {
                        lo: i64::MIN,
                        hi: i64::MAX,
                    }
                }
                BinaryOp::In | BinaryOp::NotIn => match (&lt, &rt) {
                    (IrType::Enum(e1), IrType::Set(e2)) if e1 == e2 => IrType::Bool,
                    (IrType::Region, IrType::RegionSet) => IrType::Bool,
                    _ => {
                        return Err(CompileError::Check(format!(
                            "`in`/`!in` requires (Enum, set<Enum>) or (Region, set<Region>), got ({lt:?}, {rt:?})"
                        )));
                    }
                },
                BinaryOp::Subset => match (&lt, &rt) {
                    (IrType::Set(e1), IrType::Set(e2)) if e1 == e2 => IrType::Bool,
                    (IrType::RegionSet, IrType::RegionSet) => IrType::Bool,
                    _ => {
                        return Err(CompileError::Check(format!(
                            "`subset` requires matching set types, got ({lt:?}, {rt:?})"
                        )));
                    }
                },
                BinaryOp::Union | BinaryOp::Intersect | BinaryOp::Diff => match (&lt, &rt) {
                    (IrType::Set(e1), IrType::Set(e2)) if e1 == e2 => IrType::Set(*e1),
                    (IrType::RegionSet, IrType::RegionSet) => IrType::RegionSet,
                    _ => {
                        return Err(CompileError::Check(format!(
                            "set operator {op:?} requires matching set types"
                        )));
                    }
                },
            };
            Ok((IrExpr::Binary(*op, Box::new(l), Box::new(r)), res_ty))
        }
        Expr::Call(name, args) => lower_builtin_call(sym, name, args, ctx),
        Expr::Quantifier {
            kind,
            var,
            domain,
            body,
        } => lower_quantifier_expr(sym, *kind, var, domain, body, ctx),
        Expr::SetFilter { set, var, pred } => lower_set_filter(sym, set, var, pred, ctx),
        Expr::Sum { domain, var, body } => lower_sum_expr(sym, domain, var, body, ctx),
        Expr::Fold {
            domain,
            init,
            acc_var,
            elem_var,
            body,
        } => lower_fold_expr(sym, domain, init, acc_var, elem_var, body, ctx, hint),
        Expr::ChooseOne {
            domain,
            var,
            pred,
            default,
        } => lower_choose_one_expr(sym, domain, var, pred, default, ctx, hint),
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            let (c, ct) = lower_expr(sym, cond, ctx)?;
            if ct != IrType::Bool {
                return Err(CompileError::Check("if-expression condition must be bool".into()));
            }
            let (t, tt) = lower_expr_hint(sym, then_br, ctx, hint)?;
            let (e, et) = lower_expr_hint(sym, else_br, ctx, hint.or(Some(&tt)))?;
            if !types_compatible(&tt, &et) {
                return Err(CompileError::Check(format!(
                    "if-expression branches have incompatible types {tt:?} vs {et:?}"
                )));
            }
            Ok((
                IrExpr::If {
                    cond: Box::new(c),
                    then_br: Box::new(t),
                    else_br: Box::new(e),
                },
                tt,
            ))
        }
        Expr::MapLit(entries) => {
            let Some(map_ty @ IrType::Map { key, value }) = hint else {
                return Err(CompileError::Check(
                    "map literal `{ K: v, .. }` needs a map-typed context (assignment, initializer, or comparison with a map)".into(),
                ));
            };
            let per_key = resolve_map_entries(sym, *key, entries, "map literal")?;
            let mut ir_entries = Vec::new();
            for e in per_key {
                let (ie, ety) = lower_expr_hint(sym, e, ctx, Some(value))?;
                if !types_compatible(value, &ety) {
                    return Err(CompileError::Check(format!(
                        "map literal entry has type {ety:?}, expected {value:?}"
                    )));
                }
                ir_entries.push(ie);
            }
            Ok((
                IrExpr::MapLit {
                    value_ty: (**value).clone(),
                    entries: ir_entries,
                },
                map_ty.clone(),
            ))
        }
        Expr::Index(base, key) => {
            let (im, mty) = lower_expr(sym, base, ctx)?;
            match &mty {
                IrType::Map { key: kid, value } => {
                    let (ik, kty) = lower_expr(sym, key, ctx)?;
                    if kty != IrType::Enum(*kid) {
                        return Err(CompileError::Check(format!(
                            "map key must be a '{}' variant, got {kty:?}",
                            sym.enums[*kid as usize].name
                        )));
                    }
                    Ok((
                        IrExpr::Index {
                            value_ty: (**value).clone(),
                            map: Box::new(im),
                            key: Box::new(ik),
                        },
                        (**value).clone(),
                    ))
                }
                IrType::List { elem, .. } => {
                    let (ik, kty) = lower_expr(sym, key, ctx)?;
                    if !is_int_type(&kty) {
                        return Err(CompileError::Check(format!(
                            "list index must be an integer, got {kty:?}"
                        )));
                    }
                    Ok((
                        IrExpr::ListNth {
                            elem_ty: (**elem).clone(),
                            list: Box::new(im),
                            index: Box::new(ik),
                        },
                        (**elem).clone(),
                    ))
                }
                _ => Err(CompileError::Check(format!(
                    "indexing `e[k]` requires a map or list, got {mty:?}"
                ))),
            }
        }
        Expr::MapUpdate { map, key, value } => {
            let (im, mty) = lower_expr_hint(sym, map, ctx, hint)?;
            let IrType::Map { key: kid, value: vty } = &mty else {
                return Err(CompileError::Check(format!(
                    "`with [k := v]` requires a map, got {mty:?}"
                )));
            };
            let (ik, kty) = lower_expr(sym, key, ctx)?;
            if kty != IrType::Enum(*kid) {
                return Err(CompileError::Check(format!(
                    "map key must be a '{}' variant, got {kty:?}",
                    sym.enums[*kid as usize].name
                )));
            }
            let (iv, ety) = lower_expr_hint(sym, value, ctx, Some(vty))?;
            if !types_compatible(vty, &ety) {
                return Err(CompileError::Check(format!(
                    "`with [k := v]` value has type {ety:?}, expected {vty:?}"
                )));
            }
            Ok((
                IrExpr::MapUpdate {
                    value_ty: (**vty).clone(),
                    map: Box::new(im),
                    key: Box::new(ik),
                    value: Box::new(iv),
                },
                mty.clone(),
            ))
        }
        Expr::Match { scrutinee, arms } => lower_match(sym, scrutinee, arms, ctx, hint),
        Expr::MatchTuple {
            scrutinees,
            arms,
            default,
        } => lower_match_tuple(sym, scrutinees, arms, default.as_deref(), ctx, hint),
        Expr::Let { name, value, body } => {
            if is_record_expr(sym, value, ctx) {
                let (rname, rfields) = lower_record_expr(sym, value, ctx, None)?;
                let mut next_rlets = ctx.record_lets.to_vec();
                next_rlets.push((name.clone(), rname, rfields));
                let inner_ctx = ExprCtx {
                    record_lets: &next_rlets,
                    ..ctx
                };
                return lower_expr_hint(sym, body, inner_ctx, hint);
            }
            let (val_ir, val_ty) = lower_expr(sym, value, ctx)?;
            let mut next_lets = ctx.let_env.to_vec();
            next_lets.push((name.clone(), val_ir, val_ty));
            let inner_ctx = ExprCtx {
                let_env: &next_lets,
                ..ctx
            };
            lower_expr_hint(sym, body, inner_ctx, hint)
        }
        Expr::FieldAccess(base, field) => {
            if let Some(res) = try_lower_clock_field_access(sym, base, field, ctx)? {
                return Ok(res);
            }
            if let Some(res) = try_lower_actor_field_access(sym, base, field, ctx)? {
                return Ok(res);
            }
            let (rec_name, fields) = lower_record_expr(sym, base, ctx, None)?;
            fields
                .into_iter()
                .find(|(fn_, _, _)| fn_ == field)
                .map(|(_, ir, ty)| (ir, ty))
                .ok_or_else(|| {
                    CompileError::Check(format!(
                        "record '{rec_name}' has no field '{field}'"
                    ))
                })
        }
        Expr::RecordLit { name, .. } => Err(CompileError::Check(format!(
            "record literal '{name} {{ .. }}' cannot be used as a standalone scalar value (project a field `.f`, compare with `==`/`!=`, assign to a record state var, or bind in `let`)"
        ))),
        Expr::RecordUpdate { .. } => Err(CompileError::Check(
            "record update `r with { .. }` cannot be used as a standalone scalar value (project a field `.f`, compare with `==`/`!=`, assign to a record state var, or bind in `let`)".into(),
        )),
        Expr::InWindow { slot, start, end } => lower_in_window_expr(sym, slot, start, end, ctx),
        Expr::ListLit(items) => {
            if let Some(list_ty @ IrType::List { elem, max_len }) = hint {
                if items.len() > *max_len as usize {
                    return Err(CompileError::Check(format!(
                        "list literal has {} element(s), exceeding capacity {max_len}",
                        items.len()
                    )));
                }
                let mut ir_elems = Vec::with_capacity(items.len());
                for item in items {
                    let (ie, ety) = lower_expr_hint(sym, item, ctx, Some(elem))?;
                    if !types_compatible(elem, &ety) {
                        return Err(CompileError::Check(format!(
                            "list literal element has type {ety:?}, expected {elem:?}"
                        )));
                    }
                    ir_elems.push(ie);
                }
                return Ok((
                    IrExpr::ListLit {
                        elem_ty: (**elem).clone(),
                        max_len: *max_len,
                        elems: ir_elems,
                    },
                    list_ty.clone(),
                ));
            }
            if items.is_empty() {
                return Err(CompileError::Check(
                    "empty list literal `[]` needs a list-typed context (assignment, initializer, or comparison with a list)".into(),
                ));
            }
            if items.len() > MAX_LIST_LEN {
                return Err(CompileError::Check(format!(
                    "list literal has {} element(s), exceeding maximum capacity {MAX_LIST_LEN}",
                    items.len()
                )));
            }
            let mut ir_elems = Vec::with_capacity(items.len());
            let mut inferred: Option<IrType> = None;
            for item in items {
                let (ie, ety) = lower_expr(sym, item, ctx)?;
                if matches!(
                    ety,
                    IrType::Set(_) | IrType::RegionSet | IrType::Map { .. } | IrType::List { .. }
                ) {
                    return Err(CompileError::Check(format!(
                        "list literal elements must be scalar, got {ety:?}"
                    )));
                }
                match &mut inferred {
                    None => inferred = Some(ety),
                    Some(IrType::IntRange { lo, hi }) => {
                        if let IrType::IntRange { lo: el, hi: eh } = ety {
                            *lo = (*lo).min(el);
                            *hi = (*hi).max(eh);
                        } else {
                            return Err(CompileError::Check(format!(
                                "mixed element types inside list literal: int vs {ety:?}"
                            )));
                        }
                    }
                    Some(prev) if !types_compatible(prev, &ety) => {
                        return Err(CompileError::Check(format!(
                            "mixed element types inside list literal: {prev:?} vs {ety:?}"
                        )));
                    }
                    _ => {}
                }
                ir_elems.push(ie);
            }
            let elem_ty = inferred.unwrap();
            let max_len = items.len() as u8;
            Ok((
                IrExpr::ListLit {
                    elem_ty: elem_ty.clone(),
                    max_len,
                    elems: ir_elems,
                },
                IrType::List {
                    elem: Box::new(elem_ty),
                    max_len,
                },
            ))
        }
    }
}


pub(super) fn lower_match_pattern_val(
    sym: &SymTab,
    pat: &MatchPattern,
    sty: &IrType,
) -> Result<Option<Value>, CompileError> {
    match (pat, sty) {
        (MatchPattern::Wildcard, _) => Ok(None),
        (MatchPattern::Name(n), IrType::Enum(eid)) => {
            let vid = sym.enums[*eid as usize]
                .variants
                .iter()
                .position(|v| v == n)
                .ok_or_else(|| {
                    CompileError::Check(format!(
                        "`match` pattern '{n}' is not a variant of enum '{}'",
                        sym.enums[*eid as usize].name
                    ))
                })?;
            Ok(Some(Value::Enum(vid as u16)))
        }
        (MatchPattern::Name(n), IrType::Region) => {
            let &rid = sym.region_by_name.get(n).ok_or_else(|| {
                CompileError::Check(format!("`match` pattern '{n}' is not a region"))
            })?;
            Ok(Some(Value::Region(rid)))
        }
        (MatchPattern::Name(n), IrType::Bool) if n == "true" || n == "false" => {
            Ok(Some(Value::Bool(n == "true")))
        }
        (MatchPattern::Int(k), IrType::IntRange { lo, hi }) => {
            if *k < *lo || *k > *hi {
                return Err(CompileError::Check(format!(
                    "`match` integer pattern {k} is outside scrutinee range {lo}..{hi}"
                )));
            }
            Ok(Some(Value::Int(*k)))
        }
        (p, t) => Err(CompileError::Check(format!(
            "`match` pattern {p:?} does not fit scrutinee type {t:?}"
        ))),
    }
}

pub(super) fn format_match_pattern_label(pats: &[MatchPattern]) -> String {
    let parts: Vec<String> = pats
        .iter()
        .map(|p| match p {
            MatchPattern::Name(n) => n.clone(),
            MatchPattern::Int(k) => k.to_string(),
            MatchPattern::Wildcard => "_".into(),
        })
        .collect();
    if parts.len() == 1 {
        parts.into_iter().next().unwrap()
    } else {
        format!("({})", parts.join(", "))
    }
}

pub(super) fn build_tuple_arm_cond(scrutinees: &[IrExpr], values: &[Option<Value>]) -> IrExpr {
    let mut cond: Option<IrExpr> = None;
    for (s, v) in scrutinees.iter().zip(values.iter()) {
        if let Some(val) = v {
            let eq = IrExpr::Binary(
                BinaryOp::Eq,
                Box::new(s.clone()),
                Box::new(IrExpr::Const(*val)),
            );
            cond = Some(match cond {
                Some(prev) => IrExpr::Binary(BinaryOp::And, Box::new(prev), Box::new(eq)),
                None => eq,
            });
        }
    }
    cond.unwrap_or(IrExpr::Const(Value::Bool(true)))
}

pub(super) fn lower_match_tuple(
    sym: &SymTab,
    scrutinees: &[Expr],
    arms: &[(Vec<MatchPattern>, Expr)],
    default: Option<&Expr>,
    ctx: ExprCtx<'_>,
    hint: Option<&IrType>,
) -> Result<(IrExpr, IrType), CompileError> {
    if scrutinees.is_empty() {
        return Err(CompileError::Check("`match` requires at least one scrutinee".into()));
    }
    if arms.is_empty() && default.is_none() {
        return Err(CompileError::Check("`match` needs at least one arm".into()));
    }
    let mut ir_scruts = Vec::with_capacity(scrutinees.len());
    let mut scrut_tys = Vec::with_capacity(scrutinees.len());
    for s in scrutinees {
        let (is, sty) = lower_expr(sym, s, ctx)?;
        ir_scruts.push(is);
        scrut_tys.push(sty);
    }
    let mut res_ty: Option<IrType> = None;
    let mut lowered_arms: Vec<(Vec<Option<Value>>, IrExpr, IrExpr)> = Vec::with_capacity(arms.len());
    let mut seen_pats: Vec<Vec<Option<Value>>> = Vec::new();
    for (pats, body) in arms {
        if pats.len() != scrutinees.len() {
            return Err(CompileError::Check(format!(
                "`match` tuple arm has {} pattern(s), expected {}",
                pats.len(),
                scrutinees.len()
            )));
        }
        let mut vals = Vec::with_capacity(pats.len());
        for (p, sty) in pats.iter().zip(scrut_tys.iter()) {
            vals.push(lower_match_pattern_val(sym, p, sty)?);
        }
        if seen_pats.contains(&vals) {
            return Err(CompileError::Check(format!(
                "`match` has a duplicate arm for {}",
                format_match_pattern_label(pats)
            )));
        }
        seen_pats.push(vals.clone());
        let (ib, bty) = lower_expr_hint(sym, body, ctx, hint.or(res_ty.as_ref()))?;
        match res_ty.clone() {
            Some(rt) if !types_compatible(&rt, &bty) => {
                return Err(CompileError::Check(format!(
                    "`match` arms have incompatible types {rt:?} vs {bty:?}"
                )));
            }
            Some(IrType::IntRange { lo, hi }) => {
                if let IrType::IntRange { lo: blo, hi: bhi } = bty {
                    res_ty = Some(IrType::IntRange {
                        lo: lo.min(blo),
                        hi: hi.max(bhi),
                    });
                }
            }
            Some(_) => {}
            None => res_ty = Some(bty),
        }
        let cond = build_tuple_arm_cond(&ir_scruts, &vals);
        lowered_arms.push((vals, cond, ib));
    }
    let else_expr = if let Some(def) = default {
        let (id, dty) = lower_expr_hint(sym, def, ctx, hint.or(res_ty.as_ref()))?;
        match res_ty.clone() {
            Some(rt) if !types_compatible(&rt, &dty) => {
                return Err(CompileError::Check(format!(
                    "`match` default arm has incompatible type {dty:?} vs {rt:?}"
                )));
            }
            Some(IrType::IntRange { lo, hi }) => {
                if let IrType::IntRange { lo: blo, hi: bhi } = dty {
                    res_ty = Some(IrType::IntRange {
                        lo: lo.min(blo),
                        hi: hi.max(bhi),
                    });
                }
            }
            Some(_) => {}
            None => res_ty = Some(dty),
        }
        id
    } else {
        // Pure expression tuple match without `_ =>` must cover every static Cartesian tuple.
        let mut domain_vals: Vec<Vec<Value>> = Vec::with_capacity(scrut_tys.len());
        let mut prod: u128 = 1;
        for sty in &scrut_tys {
            let sz = sym.domain_size(sty).unwrap_or(0);
            prod = prod.saturating_mul(sz);
            if sz == 0 || prod > 4096 {
                return Err(CompileError::Check(
                    "non-exhaustive tuple `match` expression: add a `_ => ...` arm or use bounded domains".into(),
                ));
            }
            let vals: Vec<Value> = match sty {
                IrType::Bool => vec![Value::Bool(false), Value::Bool(true)],
                IrType::Enum(eid) => (0..sym.enums[*eid as usize].variants.len())
                    .map(|v| Value::Enum(v as u16))
                    .collect(),
                IrType::Region => (0..sym.regions.len())
                    .map(|r| Value::Region(r as u16))
                    .collect(),
                IrType::IntRange { lo, hi } => (*lo..=*hi).map(Value::Int).collect(),
                _ => Vec::new(),
            };
            domain_vals.push(vals);
        }
        let mut tuples: Vec<Vec<Value>> = vec![Vec::new()];
        for dv in &domain_vals {
            let mut next = Vec::with_capacity(tuples.len() * dv.len());
            for prefix in &tuples {
                for &v in dv {
                    let mut row = prefix.clone();
                    row.push(v);
                    next.push(row);
                }
            }
            tuples = next;
        }
        for t in &tuples {
            let covered = lowered_arms.iter().any(|(arm_vals, _, _)| {
                arm_vals
                    .iter()
                    .zip(t.iter())
                    .all(|(p, v)| p.is_none() || *p == Some(*v))
            });
            if !covered {
                return Err(CompileError::Check(
                    "non-exhaustive tuple `match` expression: cover every combination or add a `_ => ...` arm".into(),
                ));
            }
        }
        // Last arm is guaranteed to hold when all earlier arms failed.
        lowered_arms.pop().unwrap().2
    };

    let folded = lowered_arms
        .into_iter()
        .rev()
        .fold(else_expr, |acc, (_, cond, body)| IrExpr::If {
            cond: Box::new(cond),
            then_br: Box::new(body),
            else_br: Box::new(acc),
        });
    Ok((folded, res_ty.unwrap_or(IrType::Bool)))
}

pub(super) fn lower_match(
    sym: &SymTab,
    scrutinee: &Expr,
    arms: &[(MatchPattern, Expr)],
    ctx: ExprCtx<'_>,
    hint: Option<&IrType>,
) -> Result<(IrExpr, IrType), CompileError> {
    let (is, sty) = lower_expr(sym, scrutinee, ctx)?;
    if arms.is_empty() {
        return Err(CompileError::Check("`match` needs at least one arm".into()));
    }
    let mut ir_arms: Vec<(Value, IrExpr)> = Vec::new();
    let mut default: Option<Box<IrExpr>> = None;
    let mut res_ty: Option<IrType> = None;
    for (idx, (pat, body)) in arms.iter().enumerate() {
        if default.is_some() {
            return Err(CompileError::Check(format!(
                "`match` arm #{idx} is unreachable (after `_`)"
            )));
        }
        let (ib, bty) = lower_expr_hint(sym, body, ctx, hint.or(res_ty.as_ref()))?;
        match res_ty.clone() {
            Some(rt) if !types_compatible(&rt, &bty) => {
                return Err(CompileError::Check(format!(
                    "`match` arms have incompatible types {rt:?} vs {bty:?}"
                )));
            }
            Some(IrType::IntRange { lo, hi }) => {
                // Widen the result range to cover every arm.
                if let IrType::IntRange { lo: blo, hi: bhi } = bty {
                    res_ty = Some(IrType::IntRange {
                        lo: lo.min(blo),
                        hi: hi.max(bhi),
                    });
                }
            }
            Some(_) => {}
            None => res_ty = Some(bty),
        }
        let val = match (pat, &sty) {
            (MatchPattern::Wildcard, _) => {
                default = Some(Box::new(ib));
                continue;
            }
            (MatchPattern::Name(n), IrType::Enum(eid)) => {
                let vid = sym.enums[*eid as usize]
                    .variants
                    .iter()
                    .position(|v| v == n)
                    .ok_or_else(|| {
                        CompileError::Check(format!(
                            "`match` pattern '{n}' is not a variant of enum '{}'",
                            sym.enums[*eid as usize].name
                        ))
                    })?;
                Value::Enum(vid as u16)
            }
            (MatchPattern::Name(n), IrType::Region) => {
                let &rid = sym.region_by_name.get(n).ok_or_else(|| {
                    CompileError::Check(format!("`match` pattern '{n}' is not a region"))
                })?;
                Value::Region(rid)
            }
            (MatchPattern::Name(n), IrType::Bool) if n == "true" || n == "false" => {
                Value::Bool(n == "true")
            }
            (MatchPattern::Int(k), IrType::IntRange { .. }) => Value::Int(*k),
            (p, t) => {
                return Err(CompileError::Check(format!(
                    "`match` pattern {p:?} does not fit scrutinee type {t:?}"
                )));
            }
        };
        if ir_arms.iter().any(|(v, _)| *v == val) {
            return Err(CompileError::Check(format!(
                "`match` has a duplicate arm for {pat:?}"
            )));
        }
        ir_arms.push((val, ib));
    }
    if default.is_none() {
        let covered = ir_arms.len() as u128;
        let total = sym.domain_size(&sty);
        let exhaustive = match (&sty, total) {
            (IrType::IntRange { lo, hi }, Some(n)) => {
                n == covered
                    && ir_arms
                        .iter()
                        .all(|(v, _)| matches!(v, Value::Int(k) if k >= lo && k <= hi))
            }
            (_, Some(n)) => n == covered,
            _ => false,
        };
        if !exhaustive {
            return Err(CompileError::Check(format!(
                "non-exhaustive `match` over {sty:?}: cover every value or add a `_ => ...` arm"
            )));
        }
    }
    Ok((
        IrExpr::Match {
            scrutinee: Box::new(is),
            arms: ir_arms,
            default,
        },
        res_ty.unwrap_or(IrType::Bool),
    ))
}

pub(super) fn expect_region_arg(sym: &SymTab, args: &[Expr], idx: usize, fn_name: &str) -> Result<u16, CompileError> {
    match args.get(idx) {
        Some(Expr::Ident(r)) => sym.region_by_name.get(r).copied().ok_or_else(|| {
            CompileError::Check(format!("{fn_name}(): unknown region '{r}'"))
        }),
        _ => Err(CompileError::Check(format!(
            "{fn_name}(): expected region identifier at argument {idx}"
        ))),
    }
}

pub(super) fn lower_builtin_call(
    sym: &SymTab,
    name: &str,
    args: &[Expr],
    ctx: ExprCtx<'_>,
) -> Result<(IrExpr, IrType), CompileError> {
    if let Some(res) = try_lower_actor_builtin_call(sym, name, args, ctx)? {
        return Ok(res);
    }
    match name {
        "at" => {
            if args.len() != 1 {
                return Err(CompileError::Check("at(Region) takes 1 argument".into()));
            }
            if let Expr::Ident(r) = &args[0]
                && let Some(&rid) = sym.region_by_name.get(r)
            {
                return Ok((IrExpr::At(rid), IrType::Bool));
            }
            // Non-literal region (e.g. a `region` action parameter): `at(r)` == `loc == r`.
            let (ir, ty) = lower_expr(sym, &args[0], ctx)?;
            if ty != IrType::Region {
                return Err(CompileError::Check("at(): expected a region".into()));
            }
            let loc = sym
                .loc_var
                .ok_or_else(|| CompileError::Check("at(): program has no region state variable".into()))?;
            Ok((
                IrExpr::Binary(BinaryOp::Eq, Box::new(IrExpr::Var(loc)), Box::new(ir)),
                IrType::Bool,
            ))
        }
        "visit_count" => {
            if args.len() != 1 {
                return Err(CompileError::Check("visit_count(Node) takes 1 argument".into()));
            }
            match &args[0] {
                Expr::Ident(n) => {
                    let &nid = sym.node_by_name.get(n).ok_or_else(|| {
                        CompileError::Check(format!("visit_count(): unknown dialogue node '{n}'"))
                    })?;
                    if sym.ambient_nodes.contains(nid as u32) {
                        return Err(CompileError::Check(format!(
                            "visit_count({n}): ambient dialogue node is zero-state-cost and cannot be tracked via visit_count()"
                        )));
                    }
                    sym.visit_counted
                        .set(sym.visit_counted.get().insert(nid as u32));
                    Ok((IrExpr::VisitCount(nid), IrType::IntRange { lo: 0, hi: 255 }))
                }
                _ => Err(CompileError::Check("visit_count() expects dialogue node title".into())),
            }
        }
        "can_reach" => {
            if args.len() != 1 {
                return Err(CompileError::Check("can_reach(Region) takes 1 argument".into()));
            }
            let rid = expect_region_arg(sym, args, 0, "can_reach")?;
            Ok((IrExpr::CanReach(rid), IrType::Bool))
        }
        "adjacent" => {
            if args.len() != 2 {
                return Err(CompileError::Check("adjacent(R1, R2) takes 2 arguments".into()));
            }
            let r1 = expect_region_arg(sym, args, 0, "adjacent")?;
            let r2 = expect_region_arg(sym, args, 1, "adjacent")?;
            Ok((IrExpr::Adjacent(r1, r2), IrType::Bool))
        }
        "reachable" => {
            if args.len() != 2 {
                return Err(CompileError::Check("reachable(R1, R2) takes 2 arguments".into()));
            }
            let r1 = expect_region_arg(sym, args, 0, "reachable")?;
            let r2 = expect_region_arg(sym, args, 1, "reachable")?;
            Ok((IrExpr::Reachable(r1, r2), IrType::Bool))
        }
        "visited" => {
            if args.len() != 1 {
                return Err(CompileError::Check("visited(Node) takes 1 argument".into()));
            }
            match &args[0] {
                Expr::Ident(n) => {
                    let &nid = sym.node_by_name.get(n).ok_or_else(|| {
                        CompileError::Check(format!("visited(): unknown dialogue node '{n}'"))
                    })?;
                    if sym.ambient_nodes.contains(nid as u32) {
                        return Err(CompileError::Check(format!(
                            "visited({n}): ambient dialogue node is zero-state-cost and cannot be tracked via visited()"
                        )));
                    }
                    sym.visit_tracked
                        .set(sym.visit_tracked.get().insert(nid as u32));
                    Ok((IrExpr::Visited(nid), IrType::Bool))
                }
                _ => Err(CompileError::Check("visited() expects dialogue node title".into())),
            }
        }
        "at_node" => {
            if args.len() != 1 {
                return Err(CompileError::Check("at_node(Node) takes 1 argument".into()));
            }
            match &args[0] {
                Expr::Ident(n) => {
                    let &nid = sym.node_by_name.get(n).ok_or_else(|| {
                        CompileError::Check(format!("at_node(): unknown dialogue node '{n}'"))
                    })?;
                    if sym.ambient_nodes.contains(nid as u32) {
                        return Err(CompileError::Check(format!(
                            "at_node({n}): ambient dialogue node is zero-state-cost and cannot be observed via at_node()"
                        )));
                    }
                    Ok((IrExpr::AtNode(nid), IrType::Bool))
                }
                _ => Err(CompileError::Check("at_node() expects dialogue node title".into())),
            }
        }
        "enabled" => {
            if args.len() != 1 {
                return Err(CompileError::Check("enabled(Action) takes 1 argument".into()));
            }
            match &args[0] {
                Expr::Ident(a) => {
                    let &aid = sym.action_by_name.get(a).ok_or_else(|| {
                        CompileError::Check(format!("enabled(): unknown action '{a}'"))
                    })?;
                    Ok((IrExpr::Enabled(aid), IrType::Bool))
                }
                _ => Err(CompileError::Check("enabled() expects action name".into())),
            }
        }
        "min" | "max" => {
            if args.len() != 2 {
                return Err(CompileError::Check(format!("{name}(a, b) takes 2 arguments")));
            }
            let (a, ta) = lower_expr(sym, &args[0], ctx)?;
            let (b, tb) = lower_expr(sym, &args[1], ctx)?;
            if !is_int_type(&ta) || !is_int_type(&tb) {
                return Err(CompileError::Check(format!("{name}() requires integers")));
            }
            let node = if name == "min" {
                IrExpr::Min(Box::new(a), Box::new(b))
            } else {
                IrExpr::Max(Box::new(a), Box::new(b))
            };
            Ok((
                node,
                IrType::IntRange {
                    lo: i64::MIN,
                    hi: i64::MAX,
                },
            ))
        }
        "clamp" => {
            if args.len() != 3 {
                return Err(CompileError::Check("clamp(x, lo, hi) takes 3 arguments".into()));
            }
            let (x, tx) = lower_expr(sym, &args[0], ctx)?;
            let (lo, tlo) = lower_expr(sym, &args[1], ctx)?;
            let (hi, thi) = lower_expr(sym, &args[2], ctx)?;
            if !is_int_type(&tx) || !is_int_type(&tlo) || !is_int_type(&thi) {
                return Err(CompileError::Check("clamp() requires integers".into()));
            }
            Ok((
                IrExpr::Clamp(Box::new(x), Box::new(lo), Box::new(hi)),
                IrType::IntRange {
                    lo: i64::MIN,
                    hi: i64::MAX,
                },
            ))
        }
        "deadline_passed" => {
            if args.len() != 1 {
                return Err(CompileError::Check(
                    "deadline_passed(Clock) takes 1 argument".into(),
                ));
            }
            let Expr::Ident(cname) = &args[0] else {
                return Err(CompileError::Check(
                    "deadline_passed(Clock) expects a clock identifier".into(),
                ));
            };
            let &cid = sym.clock_by_name.get(cname).ok_or_else(|| {
                CompileError::Check(format!("deadline_passed: unknown clock '{cname}'"))
            })?;
            Ok((clock_deadline_passed_expr(&sym.clocks[cid as usize]), IrType::Bool))
        }
        "exhausted" => {
            if args.len() != 1 {
                return Err(CompileError::Check(
                    "exhausted(Clock) takes 1 argument".into(),
                ));
            }
            let Expr::Ident(cname) = &args[0] else {
                return Err(CompileError::Check(
                    "exhausted(Clock) expects a clock identifier".into(),
                ));
            };
            let &cid = sym.clock_by_name.get(cname).ok_or_else(|| {
                CompileError::Check(format!("exhausted: unknown clock '{cname}'"))
            })?;
            Ok((clock_exhausted_expr(&sym.clocks[cid as usize])?, IrType::Bool))
        }
        "elapsed_slots" => {
            if args.len() != 1 {
                return Err(CompileError::Check(
                    "elapsed_slots(Clock) takes 1 argument".into(),
                ));
            }
            let Expr::Ident(cname) = &args[0] else {
                return Err(CompileError::Check(
                    "elapsed_slots(Clock) expects a clock identifier".into(),
                ));
            };
            let &cid = sym.clock_by_name.get(cname).ok_or_else(|| {
                CompileError::Check(format!("elapsed_slots: unknown clock '{cname}'"))
            })?;
            Ok(clock_elapsed_slots_expr(&sym.clocks[cid as usize]))
        }
        "abs" => {
            if args.len() != 1 {
                return Err(CompileError::Check("abs(x) takes 1 argument".into()));
            }
            let (x, tx) = lower_expr(sym, &args[0], ctx)?;
            if !is_int_type(&tx) {
                return Err(CompileError::Check("abs() requires an integer".into()));
            }
            Ok((
                IrExpr::Unary(UnaryOp::Abs, Box::new(x)),
                IrType::IntRange {
                    lo: 0,
                    hi: i64::MAX,
                },
            ))
        }
        "card" => {
            if args.len() != 1 {
                return Err(CompileError::Check("card(set) takes 1 argument".into()));
            }
            let (s, ts) = lower_expr(sym, &args[0], ctx)?;
            if !matches!(ts, IrType::Set(_) | IrType::RegionSet) {
                return Err(CompileError::Check("card() requires a set expression".into()));
            }
            Ok((
                IrExpr::Card(Box::new(s)),
                IrType::IntRange {
                    lo: 0,
                    hi: MAX_BITSET_BITS as i64,
                },
            ))
        }
        "is_empty" => {
            if args.len() != 1 {
                return Err(CompileError::Check("is_empty(x) takes 1 argument".into()));
            }
            let (s, ts) = lower_expr(sym, &args[0], ctx)?;
            if !matches!(ts, IrType::Set(_) | IrType::RegionSet | IrType::List { .. }) {
                return Err(CompileError::Check(
                    "is_empty() requires a set or list expression".into(),
                ));
            }
            Ok((IrExpr::IsEmpty(Box::new(s)), IrType::Bool))
        }
        "len" => {
            if args.len() != 1 {
                return Err(CompileError::Check("len(list) takes 1 argument".into()));
            }
            let (l, lt) = lower_expr(sym, &args[0], ctx)?;
            let IrType::List { max_len, .. } = lt else {
                return Err(CompileError::Check(format!(
                    "len() requires a list expression, got {lt:?}"
                )));
            };
            Ok((
                IrExpr::ListLen(Box::new(l)),
                IrType::IntRange {
                    lo: 0,
                    hi: max_len as i64,
                },
            ))
        }
        "head" | "last" => {
            if args.len() != 1 {
                return Err(CompileError::Check(format!("{name}(list) takes 1 argument")));
            }
            let (l, lt) = lower_expr(sym, &args[0], ctx)?;
            let IrType::List { elem, .. } = lt else {
                return Err(CompileError::Check(format!(
                    "{name}() requires a list expression, got {lt:?}"
                )));
            };
            let elem_ty = (*elem).clone();
            let node = if name == "head" {
                IrExpr::ListHead {
                    elem_ty: elem_ty.clone(),
                    list: Box::new(l),
                }
            } else {
                IrExpr::ListLast {
                    elem_ty: elem_ty.clone(),
                    list: Box::new(l),
                }
            };
            Ok((node, elem_ty))
        }
        "tail" | "pop" => {
            if args.len() != 1 {
                return Err(CompileError::Check(format!("{name}(list) takes 1 argument")));
            }
            let (l, lt) = lower_expr(sym, &args[0], ctx)?;
            if !matches!(lt, IrType::List { .. }) {
                return Err(CompileError::Check(format!(
                    "{name}() requires a list expression, got {lt:?}"
                )));
            }
            let node = if name == "tail" {
                IrExpr::ListTail(Box::new(l))
            } else {
                IrExpr::ListPop(Box::new(l))
            };
            Ok((node, lt))
        }
        "nth" => {
            if args.len() != 2 {
                return Err(CompileError::Check("nth(list, index) takes 2 arguments".into()));
            }
            let (l, lt) = lower_expr(sym, &args[0], ctx)?;
            let IrType::List { elem, .. } = lt else {
                return Err(CompileError::Check(format!(
                    "nth() requires a list as first argument, got {lt:?}"
                )));
            };
            let (idx, ity) = lower_expr(sym, &args[1], ctx)?;
            if !is_int_type(&ity) {
                return Err(CompileError::Check(format!(
                    "nth() index must be an integer, got {ity:?}"
                )));
            }
            let elem_ty = (*elem).clone();
            Ok((
                IrExpr::ListNth {
                    elem_ty: elem_ty.clone(),
                    list: Box::new(l),
                    index: Box::new(idx),
                },
                elem_ty,
            ))
        }
        "append" => {
            if args.len() != 2 {
                return Err(CompileError::Check("append(list, elem) takes 2 arguments".into()));
            }
            let (l, lt) = lower_expr(sym, &args[0], ctx)?;
            let IrType::List { elem, max_len } = &lt else {
                return Err(CompileError::Check(format!(
                    "append() requires a list as first argument, got {lt:?}"
                )));
            };
            let (v, vty) = lower_expr_hint(sym, &args[1], ctx, Some(elem))?;
            if !types_compatible(elem, &vty) {
                return Err(CompileError::Check(format!(
                    "append() element has type {vty:?}, expected {elem:?}"
                )));
            }
            Ok((
                IrExpr::ListAppend {
                    elem_ty: (**elem).clone(),
                    max_len: *max_len,
                    list: Box::new(l),
                    elem: Box::new(v),
                },
                lt,
            ))
        }
        "slice" => {
            if args.len() != 3 {
                return Err(CompileError::Check("slice(list, lo, hi) takes 3 arguments".into()));
            }
            let (l, lt) = lower_expr(sym, &args[0], ctx)?;
            if !matches!(lt, IrType::List { .. }) {
                return Err(CompileError::Check(format!(
                    "slice() requires a list as first argument, got {lt:?}"
                )));
            }
            let (lo, lot) = lower_expr(sym, &args[1], ctx)?;
            let (hi, hit) = lower_expr(sym, &args[2], ctx)?;
            if !is_int_type(&lot) || !is_int_type(&hit) {
                return Err(CompileError::Check("slice() bounds must be integers".into()));
            }
            Ok((
                IrExpr::ListSlice {
                    list: Box::new(l),
                    lo: Box::new(lo),
                    hi: Box::new(hi),
                },
                lt,
            ))
        }
        "contains" => {
            if args.len() != 2 {
                return Err(CompileError::Check("contains(list, elem) takes 2 arguments".into()));
            }
            let (l, lt) = lower_expr(sym, &args[0], ctx)?;
            let IrType::List { elem, .. } = &lt else {
                return Err(CompileError::Check(format!(
                    "contains() requires a list as first argument, got {lt:?}"
                )));
            };
            let (v, vty) = lower_expr_hint(sym, &args[1], ctx, Some(elem))?;
            if !types_compatible(elem, &vty) {
                return Err(CompileError::Check(format!(
                    "contains() element has type {vty:?}, expected {elem:?}"
                )));
            }
            Ok((
                IrExpr::ListContains {
                    elem_ty: (**elem).clone(),
                    list: Box::new(l),
                    elem: Box::new(v),
                },
                IrType::Bool,
            ))
        }
        _ => {
            if let Some(def) = sym.pure_defs.get(name) {
                if args.len() != def.params.len() {
                    return Err(CompileError::Check(format!(
                        "pure def '{name}' expects {} argument(s), got {}",
                        def.params.len(),
                        args.len()
                    )));
                }
                let mut def_lets: Vec<(String, IrExpr, IrType)> = Vec::new();
                let mut def_rlets: Vec<RecordLetBinding> = Vec::new();
                for (arg_e, p) in args.iter().zip(def.params.iter()) {
                    if let TypeExpr::Enum(pr) = &p.ty
                        && sym.records.contains_key(pr)
                    {
                        let (ar, af) = lower_record_expr(sym, arg_e, ctx, Some(pr))?;
                        if &ar != pr {
                            return Err(CompileError::Check(format!(
                                "pure def '{name}': argument '{}' has record '{ar}', expected '{pr}'",
                                p.name
                            )));
                        }
                        def_rlets.push((p.name.clone(), ar, af));
                    } else {
                        let pty = resolve_pure_type(sym, &p.ty, &format!("pure def '{name}'"))?;
                        let (ir_a, aty) = lower_expr_hint(sym, arg_e, ctx, Some(&pty))?;
                        if !types_compatible(&pty, &aty) {
                            return Err(CompileError::Check(format!(
                                "pure def '{name}': argument '{}' has type {aty:?}, expected {pty:?}",
                                p.name
                            )));
                        }
                        def_lets.push((p.name.clone(), ir_a, aty));
                    }
                }
                let ret_ty = resolve_pure_type(sym, &def.ret_ty, &format!("pure def '{name}'"))?;
                let def_ctx = ExprCtx {
                    allow_primed: ctx.allow_primed,
                    allow_old: ctx.allow_old,
                    quant_env: &[],
                    locals: NO_LOCALS,
                    let_env: &def_lets,
                    record_lets: &def_rlets,
                };
                let (ir_body, bty) = lower_expr_hint(sym, &def.body, def_ctx, Some(&ret_ty))?;
                if !types_compatible(&ret_ty, &bty) {
                    return Err(CompileError::Check(format!(
                        "pure def '{name}' body has type {bty:?}, expected {ret_ty:?}"
                    )));
                }
                return Ok((ir_body, ret_ty));
            }
            Err(CompileError::Check(format!("unknown builtin or pure def '{name}()'")))
        }
    }
}

// --- Stage A Helpers: Acyclic `const`, `pure def`, and `do` Action-Call Verification (I-Q1) ---
