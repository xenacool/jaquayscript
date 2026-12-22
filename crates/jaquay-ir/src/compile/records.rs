//! Record expression scalarization and field lowering.

use super::*;
use crate::ir_values::*;
use jaquay_lang::*;
use std::collections::BTreeSet;

pub(super) fn is_record_expr(sym: &SymTab, expr: &Expr, ctx: ExprCtx<'_>) -> bool {
    match expr {
        Expr::RecordLit { .. } | Expr::RecordUpdate { .. } => true,
        Expr::Ident(name) => {
            ctx.record_lets.iter().any(|(n, _, _)| n == name) || sym.record_vars.contains_key(name)
        }
        Expr::PrimedIdent(name) | Expr::OldIdent(name) => sym.record_vars.contains_key(name),
        Expr::If { then_br, .. } => is_record_expr(sym, then_br, ctx),
        Expr::Let { body, .. } => is_record_expr(sym, body, ctx),
        Expr::Call(name, _) => sym
            .pure_defs
            .get(name)
            .is_some_and(|d| matches!(&d.ret_ty, TypeExpr::Enum(rn) if sym.records.contains_key(rn))),
        _ => false,
    }
}

pub(super) type LoweredRecord = (String, Vec<(String, IrExpr, IrType)>);

pub(super) fn lower_record_expr(
    sym: &SymTab,
    expr: &Expr,
    ctx: ExprCtx<'_>,
    expected_rec: Option<&str>,
) -> Result<LoweredRecord, CompileError> {
    match expr {
        Expr::Ident(name) => {
            for (lname, rname, fields) in ctx.record_lets.iter().rev() {
                if lname == name {
                    return Ok((rname.clone(), fields.clone()));
                }
            }
            if let Some((rname, field_vids)) = sym.record_vars.get(name) {
                let fields = field_vids
                    .iter()
                    .map(|(fn_, vid)| (fn_.clone(), IrExpr::Var(*vid), sym.vars[*vid as usize].ty.clone()))
                    .collect();
                return Ok((rname.clone(), fields));
            }
            Err(CompileError::Check(format!(
                "identifier '{name}' is not a record"
            )))
        }
        Expr::PrimedIdent(name) => {
            if !ctx.allow_primed {
                return Err(CompileError::Check(format!(
                    "primed record '{name}'' is only allowed in transition_invariant or ensures"
                )));
            }
            let Some((rname, field_vids)) = sym.record_vars.get(name) else {
                return Err(CompileError::Check(format!(
                    "unknown record variable '{name}'"
                )));
            };
            let fields = field_vids
                .iter()
                .map(|(fn_, vid)| {
                    (
                        fn_.clone(),
                        IrExpr::PrimedVar(*vid),
                        sym.vars[*vid as usize].ty.clone(),
                    )
                })
                .collect();
            Ok((rname.clone(), fields))
        }
        Expr::OldIdent(name) => {
            if !ctx.allow_old {
                return Err(CompileError::Check(format!(
                    "old({name}) is only allowed inside ensures contracts"
                )));
            }
            let Some((rname, field_vids)) = sym.record_vars.get(name) else {
                return Err(CompileError::Check(format!(
                    "unknown record variable '{name}'"
                )));
            };
            let fields = field_vids
                .iter()
                .map(|(fn_, vid)| {
                    (
                        fn_.clone(),
                        IrExpr::OldVar(*vid),
                        sym.vars[*vid as usize].ty.clone(),
                    )
                })
                .collect();
            Ok((rname.clone(), fields))
        }
        Expr::RecordLit { name, fields } => {
            let Some(rec_schema) = sym.records.get(name) else {
                return Err(CompileError::Check(format!("unknown record type '{name}'")));
            };
            if let Some(exp) = expected_rec
                && exp != name
            {
                return Err(CompileError::Check(format!(
                    "expected record '{exp}', got '{name}'"
                )));
            }
            lower_record_entries(sym, name, rec_schema, fields, ctx)
        }
        Expr::MapLit(entries) => {
            let rec_name = match expected_rec {
                Some(r) => r.to_string(),
                None => {
                    let keys: BTreeSet<&str> = entries.iter().map(|(k, _)| k.as_str()).collect();
                    let matches: Vec<&String> = sym
                        .records
                        .iter()
                        .filter(|(_, schema)| {
                            schema.len() == keys.len()
                                && schema.iter().all(|(fn_, _)| keys.contains(fn_.as_str()))
                        })
                        .map(|(n, _)| n)
                        .collect();
                    if matches.len() == 1 {
                        matches[0].clone()
                    } else {
                        return Err(CompileError::Check(
                            "record literal `{ field: val, ... }` needs a record name (e.g. `Hero { ... }`) or record-typed context".into(),
                        ));
                    }
                }
            };
            let rec_schema = sym.records.get(&rec_name).ok_or_else(|| {
                CompileError::Check(format!("unknown record type '{rec_name}'"))
            })?;
            lower_record_entries(sym, &rec_name, rec_schema, entries, ctx)
        }
        Expr::RecordUpdate { base, updates } => {
            let (rname, mut fields) = lower_record_expr(sym, base, ctx, expected_rec)?;
            let mut updated = BTreeSet::new();
            for (uname, uexpr) in updates {
                if !updated.insert(uname.clone()) {
                    return Err(CompileError::Check(format!(
                        "duplicate field '{uname}' in `with {{ .. }}` on record '{rname}'"
                    )));
                }
                let Some(slot) = fields.iter_mut().find(|(fn_, _, _)| fn_ == uname) else {
                    return Err(CompileError::Check(format!(
                        "record '{rname}' has no field '{uname}'"
                    )));
                };
                let (uir, uty) = lower_expr_hint(sym, uexpr, ctx, Some(&slot.2))?;
                if !types_compatible(&slot.2, &uty) {
                    return Err(CompileError::Check(format!(
                        "record '{rname}.{uname}' update has type {uty:?}, expected {:?}",
                        slot.2
                    )));
                }
                slot.1 = uir;
            }
            Ok((rname, fields))
        }
        Expr::If {
            cond,
            then_br,
            else_br,
        } => {
            let (c, ct) = lower_expr(sym, cond, ctx)?;
            if ct != IrType::Bool {
                return Err(CompileError::Check("if-expression condition must be bool".into()));
            }
            let (tr, tf) = lower_record_expr(sym, then_br, ctx, expected_rec)?;
            let (er, ef) = lower_record_expr(sym, else_br, ctx, Some(&tr))?;
            if tr != er {
                return Err(CompileError::Check(format!(
                    "if-expression branches return different record types '{tr}' vs '{er}'"
                )));
            }
            let merged = tf
                .into_iter()
                .zip(ef)
                .map(|((fn_, te, ty), (_, ee, _))| {
                    (
                        fn_,
                        IrExpr::If {
                            cond: Box::new(c.clone()),
                            then_br: Box::new(te),
                            else_br: Box::new(ee),
                        },
                        ty,
                    )
                })
                .collect();
            Ok((tr, merged))
        }
        Expr::Let { name, value, body } => {
            if is_record_expr(sym, value, ctx) {
                let (vr, vf) = lower_record_expr(sym, value, ctx, None)?;
                let mut next_rlets = ctx.record_lets.to_vec();
                next_rlets.push((name.clone(), vr, vf));
                let inner_ctx = ExprCtx {
                    record_lets: &next_rlets,
                    ..ctx
                };
                lower_record_expr(sym, body, inner_ctx, expected_rec)
            } else {
                let (vi, vt) = lower_expr(sym, value, ctx)?;
                let mut next_lets = ctx.let_env.to_vec();
                next_lets.push((name.clone(), vi, vt));
                let inner_ctx = ExprCtx {
                    let_env: &next_lets,
                    ..ctx
                };
                lower_record_expr(sym, body, inner_ctx, expected_rec)
            }
        }
        Expr::Call(name, args) => {
            let Some(def) = sym.pure_defs.get(name) else {
                return Err(CompileError::Check(format!(
                    "expected record expression, got call '{name}()'"
                )));
            };
            let TypeExpr::Enum(ret_rec) = &def.ret_ty else {
                return Err(CompileError::Check(format!(
                    "pure def '{name}' does not return a record"
                )));
            };
            if !sym.records.contains_key(ret_rec) {
                return Err(CompileError::Check(format!(
                    "pure def '{name}' does not return a record"
                )));
            }
            if args.len() != def.params.len() {
                return Err(CompileError::Check(format!(
                    "pure def '{name}' expects {} argument(s), got {}",
                    def.params.len(),
                    args.len()
                )));
            }
            let mut def_lets = Vec::new();
            let mut def_rlets = Vec::new();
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
            let def_ctx = ExprCtx {
                allow_primed: ctx.allow_primed,
                allow_old: ctx.allow_old,
                quant_env: &[],
                locals: NO_LOCALS,
                let_env: &def_lets,
                record_lets: &def_rlets,
            };
            lower_record_expr(sym, &def.body, def_ctx, expected_rec.or(Some(ret_rec.as_str())))
        }
        other => Err(CompileError::Check(format!(
            "expected record expression, got {other:?}"
        ))),
    }
}

pub(super) fn lower_record_entries(
    sym: &SymTab,
    rec_name: &str,
    rec_schema: &[(String, IrType)],
    entries: &[(String, Expr)],
    ctx: ExprCtx<'_>,
) -> Result<LoweredRecord, CompileError> {
    let mut slots: Vec<Option<&Expr>> = vec![None; rec_schema.len()];
    for (fname, fexpr) in entries {
        let Some(pos) = rec_schema.iter().position(|(n, _)| n == fname) else {
            return Err(CompileError::Check(format!(
                "record '{rec_name}' has no field '{fname}'"
            )));
        };
        if slots[pos].replace(fexpr).is_some() {
            return Err(CompileError::Check(format!(
                "duplicate field '{fname}' in record '{rec_name}' literal"
            )));
        }
    }
    let mut out = Vec::with_capacity(rec_schema.len());
    for ((fname, fty), slot) in rec_schema.iter().zip(slots) {
        let fexpr = slot.ok_or_else(|| {
            CompileError::Check(format!(
                "missing field '{fname}' in record '{rec_name}' literal"
            ))
        })?;
        let (ir, ty) = lower_expr_hint(sym, fexpr, ctx, Some(fty))?;
        if !types_compatible(fty, &ty) {
            return Err(CompileError::Check(format!(
                "record '{rec_name}.{fname}' has type {ty:?}, expected {fty:?}"
            )));
        }
        out.push((fname.clone(), ir, fty.clone()));
    }
    Ok((rec_name.to_string(), out))
}
