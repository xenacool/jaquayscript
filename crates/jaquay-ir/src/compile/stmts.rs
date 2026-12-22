//! Action and dialogue statement lowering and frame/type checking.

use super::*;
use crate::bitset::BitSet256;
use crate::{ir_program::*, ir_stmts::*, ir_values::*};
use jaquay_lang::*;
use std::collections::BTreeSet;

pub(super) fn lower_action_stmts(
    sym: &mut SymTab,
    stmts: &[ActionStmt],
    modifies_mask: BitSet256,
    outcome_enum: Option<u16>,
    ctx_label: &str,
    locals: &[(String, IrType)],
    let_env: &[(String, IrExpr, IrType)],
) -> Result<Vec<IrActionStmt>, CompileError> {
    let ctx = ExprCtx {
        allow_primed: false,
        allow_old: false,
        quant_env: &[],
        locals,
        let_env,
        record_lets: NO_RECORD_LETS,
    };
    let mut out = Vec::new();
    for s in stmts {
        match s {
            ActionStmt::Assign { var, op, expr } => {
                if let Some((rec_name, field_vids)) = sym.record_vars.get(var).cloned() {
                    if *op != AssignOp::Assign {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: compound assignment {op:?} is not valid on record '{var}'; assign a specific field instead"
                        )));
                    }
                    let (rhs_rec, rhs_fields) = lower_record_expr(sym, expr, ctx, Some(&rec_name))?;
                    if rhs_rec != rec_name {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: cannot assign record '{rhs_rec}' to '{var}' of record '{rec_name}'"
                        )));
                    }
                    let mut written_mask = BitSet256::EMPTY;
                    for ((fname, vid), (_, field_ir, field_ty)) in
                        field_vids.iter().zip(rhs_fields)
                    {
                        if field_ir == IrExpr::Var(*vid) {
                            continue;
                        }
                        if !modifies_mask.contains(*vid as u32) {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: mutates '{var}.{fname}' without listing '{var}' or '{var}.{fname}' in `modifies` (Hard-Core Invariant I3)"
                            )));
                        }
                        if ir_expr_reads_var_mask(&field_ir).intersects(written_mask) {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: record assignment to '{var}.{fname}' reads an earlier-updated field of '{var}' (cross-field aliasing hazard)"
                            )));
                        }
                        let vty = sym.vars[*vid as usize].ty.clone();
                        check_assign_types(&vty, AssignOp::Assign, &field_ty, &format!("{var}.{fname}"), ctx_label)?;
                        written_mask.set(*vid as u32);
                        out.push(IrActionStmt::Assign {
                            var_id: *vid,
                            op: AssignOp::Assign,
                            expr: field_ir,
                        });
                    }
                    continue;
                }
                let v = sym.lookup_var(var)?.clone();
                if !modifies_mask.contains(v.id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: mutates '{var}' without listing it in `modifies` (Hard-Core Invariant I3)"
                    )));
                }
                let (ir_e, ety) = lower_expr_hint(sym, expr, ctx, Some(&v.ty))?;
                check_assign_types(&v.ty, *op, &ety, var, ctx_label)?;
                out.push(IrActionStmt::Assign {
                    var_id: v.id,
                    op: *op,
                    expr: ir_e,
                });
            }
            ActionStmt::AssignField {
                var,
                field,
                op,
                expr,
            } => {
                if try_lower_dynamic_actor_field_assign(
                    sym,
                    var,
                    field,
                    *op,
                    expr,
                    modifies_mask,
                    ctx,
                    ctx_label,
                    &mut out,
                )? {
                    continue;
                }
                let flat_name = format!("{var}.{field}");
                let v = sym.lookup_var(&flat_name).map_err(|_| {
                    CompileError::Check(format!(
                        "{ctx_label}: unknown record or actor field '{flat_name}'"
                    ))
                })?.clone();
                if !modifies_mask.contains(v.id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: mutates '{flat_name}' without listing '{var}' or '{flat_name}' in `modifies` (Hard-Core Invariant I3)"
                    )));
                }
                let (ir_e, ety) = lower_expr_hint(sym, expr, ctx, Some(&v.ty))?;
                check_assign_types(&v.ty, *op, &ety, &flat_name, ctx_label)?;
                out.push(IrActionStmt::Assign {
                    var_id: v.id,
                    op: *op,
                    expr: ir_e,
                });
                if field == "status"
                    && let Some(&aid) = sym.actor_by_name.get(var)
                {
                    maybe_emit_party_cleanup_action(sym, aid, modifies_mask, ctx_label, &mut out)?;
                }
            }
            ActionStmt::KillActor(actor_expr) => {
                lower_kill_actor_action(sym, actor_expr, modifies_mask, ctx, ctx_label, &mut out)?;
            }
            ActionStmt::MoveActor { actor, target } => {
                lower_move_actor_action(sym, actor, target, modifies_mask, ctx, ctx_label, &mut out)?;
            }
            ActionStmt::RecruitActor(actor_expr) => {
                lower_recruit_actor_action(sym, actor_expr, modifies_mask, ctx, ctx_label, &mut out)?;
            }
            ActionStmt::DismissActor(actor_expr) => {
                lower_dismiss_actor_action(sym, actor_expr, modifies_mask, ctx, ctx_label, &mut out)?;
            }
            ActionStmt::TickClock { clock, delta } => {
                out.extend(lower_tick_clock_action(
                    sym,
                    clock,
                    delta.as_ref(),
                    modifies_mask,
                    ctx,
                    ctx_label,
                )?);
            }
            ActionStmt::RestClock { clock, delta } => {
                out.extend(lower_rest_clock_action(
                    sym,
                    clock,
                    delta.as_ref(),
                    modifies_mask,
                    ctx,
                    ctx_label,
                )?);
            }
            ActionStmt::AssignIndex { var, key, op, expr } => {
                let v = sym.lookup_var(var)?.clone();
                if !modifies_mask.contains(v.id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: mutates '{var}[..]' without listing '{var}' in `modifies` (Hard-Core Invariant I3)"
                    )));
                }
                let (ir_k, ir_e) = lower_index_assign(sym, &v, key, *op, expr, ctx, ctx_label)?;
                out.push(IrActionStmt::AssignIndex {
                    var_id: v.id,
                    key: ir_k,
                    op: *op,
                    expr: ir_e,
                });
            }
            ActionStmt::Choose {
                var,
                domain,
                cond,
                body,
                else_body,
            } => {
                if sym.var_by_name.contains_key(var) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `choose` variable '{var}' shadows a state variable"
                    )));
                }
                let (enum_id, is_region, elem_ty, set_guard) = match domain {
                    Expr::Ident(name) if name == "Region" || name == "region" => {
                        (0u16, true, IrType::Region, None)
                    }
                    Expr::Ident(name) if sym.enum_by_name.contains_key(name) => {
                        let eid = sym.enum_by_name[name];
                        (eid, false, IrType::Enum(eid), None)
                    }
                    other => {
                        let (set_ir, sty) = lower_expr(sym, other, ctx)?;
                        match sty {
                            IrType::Set(eid) => (eid, false, IrType::Enum(eid), Some(set_ir)),
                            IrType::RegionSet => (0u16, true, IrType::Region, Some(set_ir)),
                            _ => {
                                return Err(CompileError::Check(format!(
                                    "{ctx_label}: `choose` domain must be an enum, `Region`, or set expression, got {sty:?}"
                                )));
                            }
                        }
                    }
                };
                let mut inner: Vec<(String, IrType)> = locals.to_vec();
                let local_idx = inner.len() as u16;
                inner.push((var.clone(), elem_ty));
                let ictx = ExprCtx {
                    locals: &inner,
                    ..ctx
                };
                let user_cond = match cond {
                    Some(c) => {
                        let (ic, cty) = lower_expr(sym, c, ictx)?;
                        if cty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: `choose ... where` condition must be bool"
                            )));
                        }
                        Some(ic)
                    }
                    None => None,
                };
                let ir_cond = match (set_guard, user_cond) {
                    (None, uc) => uc,
                    (Some(sg), None) => Some(IrExpr::Binary(
                        BinaryOp::In,
                        Box::new(IrExpr::Local(local_idx)),
                        Box::new(sg),
                    )),
                    (Some(sg), Some(uc)) => Some(IrExpr::Binary(
                        BinaryOp::And,
                        Box::new(IrExpr::Binary(
                            BinaryOp::In,
                            Box::new(IrExpr::Local(local_idx)),
                            Box::new(sg),
                        )),
                        Box::new(uc),
                    )),
                };
                let ir_body = lower_action_stmts(
                    sym,
                    body,
                    modifies_mask,
                    outcome_enum,
                    ctx_label,
                    &inner,
                    let_env,
                )?;
                let ir_else = match else_body {
                    Some(eb) => Some(lower_action_stmts(
                        sym,
                        eb,
                        modifies_mask,
                        outcome_enum,
                        ctx_label,
                        locals,
                        let_env,
                    )?),
                    None => None,
                };
                out.push(IrActionStmt::Choose {
                    var: var.clone(),
                    enum_id,
                    is_region,
                    cond: ir_cond,
                    body: ir_body,
                    else_body: ir_else,
                });
            }
            ActionStmt::Sample {
                var,
                pool,
                cond,
                body,
                else_body,
            } => {
                let (pool_var_id, eid) = {
                    let pool_var = sym.lookup_var(pool)?;
                    let IrType::Set(eid) = pool_var.ty else {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: `sample ... from {pool}` requires '{pool}' to have type set<Enum>"
                        )));
                    };
                    (pool_var.id, eid)
                };
                if !modifies_mask.contains(pool_var_id as u32) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `sample ... from {pool}` mutates '{pool}', which is not listed in `modifies`"
                    )));
                }
                if sym.var_by_name.contains_key(var) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `sample` variable '{var}' shadows a state variable"
                    )));
                }
                let mut inner: Vec<(String, IrType)> = locals.to_vec();
                inner.push((var.clone(), IrType::Enum(eid)));
                let ictx = ExprCtx {
                    locals: &inner,
                    ..ctx
                };
                let ir_cond = match cond {
                    Some(c) => {
                        let (ic, cty) = lower_expr(sym, c, ictx)?;
                        if cty != IrType::Bool {
                            return Err(CompileError::Check(format!(
                                "{ctx_label}: `sample ... where` condition must be bool"
                            )));
                        }
                        Some(ic)
                    }
                    None => None,
                };
                let ir_body = lower_action_stmts(
                    sym,
                    body,
                    modifies_mask,
                    outcome_enum,
                    ctx_label,
                    &inner,
                    let_env,
                )?;
                let ir_else = match else_body {
                    Some(eb) => Some(lower_action_stmts(
                        sym,
                        eb,
                        modifies_mask,
                        outcome_enum,
                        ctx_label,
                        locals,
                        let_env,
                    )?),
                    None => None,
                };
                out.push(IrActionStmt::Sample {
                    var: var.clone(),
                    pool_var_id,
                    enum_id: eid,
                    cond: ir_cond,
                    body: ir_body,
                    else_body: ir_else,
                });
            }
            ActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let (ir_c, cty) = lower_expr(sym, cond, ctx)?;
                if cty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `if` condition must be bool"
                    )));
                }
                let t = lower_action_stmts(
                    sym,
                    then_body,
                    modifies_mask,
                    outcome_enum,
                    ctx_label,
                    locals,
                    let_env,
                )?;
                let e = lower_action_stmts(
                    sym,
                    else_body,
                    modifies_mask,
                    outcome_enum,
                    ctx_label,
                    locals,
                    let_env,
                )?;
                out.push(IrActionStmt::If {
                    cond: ir_c,
                    then_body: t,
                    else_body: e,
                });
            }
            ActionStmt::Nondet { branches } => {
                if branches.is_empty() {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `nondet` requires at least one branch"
                    )));
                }
                let mut ir_branches = Vec::new();
                for (lbl, body) in branches {
                    let b = lower_action_stmts(
                        sym,
                        body,
                        modifies_mask,
                        outcome_enum,
                        ctx_label,
                        locals,
                        let_env,
                    )?;
                    ir_branches.push((lbl.clone(), b));
                }
                out.push(IrActionStmt::Nondet {
                    branches: ir_branches,
                });
            }
            ActionStmt::MatchOutcome { arms } => {
                let eid = outcome_enum.ok_or_else(|| {
                    CompileError::Check(format!(
                        "{ctx_label}: `match outcome` requires a declared `-> OutcomeEnum`"
                    ))
                })?;
                let variants = sym.enums[eid as usize].variants.clone();
                let mut seen = BTreeSet::new();
                let mut ir_arms = Vec::new();
                for (vname, body) in arms {
                    if !variants.contains(vname) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: unknown outcome variant '{vname}' for enum '{}'",
                            sym.enums[eid as usize].name
                        )));
                    }
                    if !seen.insert(vname.clone()) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: duplicate outcome match arm '{vname}'"
                        )));
                    }
                    let b = lower_action_stmts(
                        sym,
                        body,
                        modifies_mask,
                        outcome_enum,
                        ctx_label,
                        locals,
                        let_env,
                    )?;
                    ir_arms.push((vname.clone(), b));
                }
                for expected in &variants {
                    if !seen.contains(expected) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: non-exhaustive `match outcome` — missing variant '{expected}'"
                        )));
                    }
                }
                out.push(IrActionStmt::MatchOutcome { arms: ir_arms });
            }
            ActionStmt::Match {
                scrutinees,
                exhaustive_reachable,
                arms,
                default_body,
            } => {
                if *exhaustive_reachable && default_body.is_some() {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `match ... exhaustive_reachable` forbids a catch-all `_` default; list every reachable combination explicitly"
                    )));
                }
                if scrutinees.is_empty() {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `match` requires at least one scrutinee"
                    )));
                }
                let mut ir_scruts = Vec::with_capacity(scrutinees.len());
                let mut scrut_tys = Vec::with_capacity(scrutinees.len());
                for sc in scrutinees {
                    let (is, sty) = lower_expr(sym, sc, ctx)?;
                    ir_scruts.push(is);
                    scrut_tys.push(sty);
                }
                let table_id = sym.reaction_tables.len() as u16;
                let mut ir_arms_meta = Vec::with_capacity(arms.len());
                let mut ir_arm_bodies = Vec::with_capacity(arms.len());
                let mut seen_pats: Vec<Vec<Option<Value>>> = Vec::new();
                for (arm_idx, (pats, body)) in arms.iter().enumerate() {
                    if pats.len() != scrutinees.len() {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: match arm has {} pattern(s), expected {}",
                            pats.len(),
                            scrutinees.len()
                        )));
                    }
                    let mut vals = Vec::with_capacity(pats.len());
                    for (p, sty) in pats.iter().zip(scrut_tys.iter()) {
                        vals.push(lower_match_pattern_val(sym, p, sty)?);
                    }
                    let pat_label = format_match_pattern_label(pats);
                    if seen_pats.contains(&vals) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: duplicate match arm '{pat_label}'"
                        )));
                    }
                    seen_pats.push(vals.clone());
                    let cond = build_tuple_arm_cond(&ir_scruts, &vals);
                    ir_arms_meta.push(IrReactionArm {
                        pattern_label: pat_label,
                        values: vals,
                        cond: cond.clone(),
                    });
                    let mut b = vec![IrActionStmt::RecordMatchArm {
                        table_id,
                        arm_idx: arm_idx as u16,
                    }];
                    b.extend(lower_action_stmts(
                        sym,
                        body,
                        modifies_mask,
                        outcome_enum,
                        ctx_label,
                        locals,
                        let_env,
                    )?);
                    ir_arm_bodies.push((cond, b));
                }
                let has_default = default_body.is_some();
                sym.reaction_tables.push(IrReactionTable {
                    id: table_id,
                    name: ctx_label.to_string(),
                    node_id: None,
                    scrutinee_types: scrut_tys,
                    scrutinees: ir_scruts,
                    arms: ir_arms_meta,
                    has_default,
                    exhaustive_reachable: *exhaustive_reachable,
                });
                let fallback = match default_body {
                    Some(def) => lower_action_stmts(
                        sym,
                        def,
                        modifies_mask,
                        outcome_enum,
                        ctx_label,
                        locals,
                        let_env,
                    )?,
                    None => vec![IrActionStmt::UncoveredMatch { table_id }],
                };
                let folded = ir_arm_bodies.into_iter().rev().fold(
                    fallback,
                    |else_body, (cond, then_body)| {
                        vec![IrActionStmt::If {
                            cond,
                            then_body,
                            else_body,
                        }]
                    },
                );
                out.extend(folded);
            }
            ActionStmt::Emit { name, args } => {
                sym.events.insert(name.clone());
                let mut ir_args = Vec::with_capacity(args.len());
                for a in args {
                    match a {
                        EmitArg::Str(s) => ir_args.push(IrEmitArg::Str(s.clone())),
                        EmitArg::Expr(e) => {
                            let (ie, ty) = lower_expr(sym, e, ctx)?;
                            ir_args.push(IrEmitArg::Expr { expr: ie, ty });
                        }
                    }
                }
                out.push(IrActionStmt::Emit {
                    name: name.clone(),
                    args: ir_args,
                });
            }
            ActionStmt::Assert(e) => {
                let (ir_e, ty) = lower_expr(sym, e, ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: assert expression must be bool"
                    )));
                }
                out.push(IrActionStmt::Assert(ir_e));
            }
            ActionStmt::Assume(e) => {
                let (ir_e, ty) = lower_expr(sym, e, ctx)?;
                if ty != IrType::Bool {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: assume expression must be bool"
                    )));
                }
                sym.assumptions
                    .push(format!("{ctx_label}: assume {e:?}"));
                out.push(IrActionStmt::Assume(ir_e));
            }
            ActionStmt::DoAction { name, args } => {
                let callee = sym.action_decls.get(name).cloned().ok_or_else(|| {
                    CompileError::Check(format!(
                        "{ctx_label}: `do {name}(..)` references unknown action '{name}'"
                    ))
                })?;
                if callee.is_host {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: cannot invoke host action '{name}' from inside another action"
                    )));
                }
                if args.len() != callee.params.len() {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `do {name}(..)` expects {} argument(s), got {}",
                        callee.params.len(),
                        args.len()
                    )));
                }
                let callee_mod = sym.resolve_modifies_mask(&callee.modifies, &format!("action '{name}'"))?;
                if !callee_mod.is_subset_of(modifies_mask) {
                    return Err(CompileError::Check(format!(
                        "{ctx_label}: `do {name}(..)` mutates state variable(s) not listed in caller's `modifies` (Hard-Core Invariant I3)"
                    )));
                }
                let mut callee_lets: Vec<(String, IrExpr, IrType)> = Vec::with_capacity(args.len());
                for (arg_expr, p) in args.iter().zip(callee.params.iter()) {
                    let pty = resolve_type(sym, &p.ty, &format!("action '{name}'"))?;
                    let (ir_arg, aty) = lower_expr_hint(sym, arg_expr, ctx, Some(&pty))?;
                    if !types_compatible(&pty, &aty) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: `do {name}(..)` argument '{}' has type {aty:?}, expected {pty:?}",
                            p.name
                        )));
                    }
                    if ir_expr_reads_var_mask(&ir_arg).intersects(callee_mod) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: `do {name}(..)` argument '{}' reads a state variable modified by '{name}' (aliasing hazard)",
                            p.name
                        )));
                    }
                    callee_lets.push((p.name.clone(), ir_arg, pty));
                }
                let callee_ctx = ExprCtx {
                    allow_primed: false,
                    allow_old: false,
                    quant_env: &[],
                    locals,
                    let_env: &callee_lets,
                    record_lets: NO_RECORD_LETS,
                };
                for clause in &callee.requires {
                    let (ir_req, rty) = lower_expr(sym, &clause.expr, callee_ctx)?;
                    if rty != IrType::Bool {
                        return Err(CompileError::Check(format!(
                            "action '{name}': requires must be bool"
                        )));
                    }
                    out.push(IrActionStmt::Assert(ir_req));
                }
                let inlined = lower_action_stmts(
                    sym,
                    &callee.body,
                    modifies_mask,
                    None,
                    ctx_label,
                    locals,
                    &callee_lets,
                )?;
                out.extend(inlined);
                if let Some(ens) = &callee.ensures {
                    if ast_expr_uses_old(ens) {
                        return Err(CompileError::Check(format!(
                            "{ctx_label}: `do {name}(..)` cannot inline callee `ensures` containing `old(...)`"
                        )));
                    }
                    let (ir_ens, ety) = lower_expr(sym, ens, callee_ctx)?;
                    if ety != IrType::Bool {
                        return Err(CompileError::Check(format!(
                            "action '{name}': ensures must be bool"
                        )));
                    }
                    out.push(IrActionStmt::Assert(ir_ens));
                }
            }
        }
    }
    Ok(out)
}


pub(super) fn check_assign_types(
    lhs: &IrType,
    op: AssignOp,
    rhs: &IrType,
    var: &str,
    ctx: &str,
) -> Result<(), CompileError> {
    match op {
        AssignOp::Assign => {
            if !types_compatible(lhs, rhs) {
                return Err(CompileError::Check(format!(
                    "{ctx}: cannot assign {rhs:?} to '{var}' of type {lhs:?}"
                )));
            }
        }
        AssignOp::AddAssign
        | AssignOp::SubAssign
        | AssignOp::SatAddAssign
        | AssignOp::SatSubAssign => {
            if !is_int_type(lhs) || !is_int_type(rhs) {
                return Err(CompileError::Check(format!(
                    "{ctx}: arithmetic compound assignment on '{var}' requires integer types"
                )));
            }
        }
    }
    Ok(())
}

pub(super) fn is_int_type(ty: &IrType) -> bool {
    matches!(ty, IrType::IntRange { .. })
}

pub(super) fn types_compatible(a: &IrType, b: &IrType) -> bool {
    match (a, b) {
        (IrType::IntRange { .. }, IrType::IntRange { .. }) => true,
        (
            IrType::List {
                elem: e1,
                max_len: m1,
            },
            IrType::List {
                elem: e2,
                max_len: m2,
            },
        ) => types_compatible(e1, e2) && m1 == m2,
        _ => a == b,
    }
}

pub(super) fn lower_index_assign(
    sym: &SymTab,
    v: &IrVar,
    key: &Expr,
    op: AssignOp,
    expr: &Expr,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
) -> Result<(IrExpr, IrExpr), CompileError> {
    match &v.ty {
        IrType::Map { key: kid, value } => {
            let (ik, kty) = lower_expr(sym, key, ctx)?;
            if kty != IrType::Enum(*kid) {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: key of '{}[..]' must be a '{}' variant, got {kty:?}",
                    v.name, sym.enums[*kid as usize].name
                )));
            }
            let (ie, ety) = lower_expr_hint(sym, expr, ctx, Some(value))?;
            check_assign_types(value, op, &ety, &format!("{}[..]", v.name), ctx_label)?;
            Ok((ik, ie))
        }
        IrType::List { elem, .. } => {
            let (ik, kty) = lower_expr(sym, key, ctx)?;
            if !is_int_type(&kty) {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: index of list '{}[..]' must be an integer, got {kty:?}",
                    v.name
                )));
            }
            let (ie, ety) = lower_expr_hint(sym, expr, ctx, Some(elem))?;
            check_assign_types(elem, op, &ety, &format!("{}[..]", v.name), ctx_label)?;
            Ok((ik, ie))
        }
        _ => Err(CompileError::Check(format!(
            "{ctx_label}: '{}' is not a map or list and cannot be indexed",
            v.name
        ))),
    }
}
