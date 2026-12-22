//! Cyclic time-of-day clock registration, wrap-around window predicates, tick/rest lowering,
//! and anti-starvation CTL formula synthesis (Issue #32).
//!
//! Lowers `clock <Name> { days: lo..hi; slots_per_day: K; [fatigue_limit: L;] };` cleanly into
//! ordinary bounded `IrVar`s (`Name.day`, `Name.slot`, optional `Name.fatigue`), preserving
//! zero-drift operational equivalence across explicit BFS, `--symbolic` ROBBD, POR, slice,
//! `jaquay-codegen`, and `save_state_json` (Invariant I1).

use super::*;
use crate::bitset::{BitSet256, MAX_BITSET_BITS};
use crate::{ir_program::*, ir_stmts::*, ir_values::*};
use jaquay_lang::*;

/// Registers scalarized state variables (`Name.day`, `Name.slot`, optional `Name.fatigue`) for
/// every declared `clock <Name> { ... };`.
pub(super) fn register_clock_vars(sym: &mut SymTab, clocks: &[ClockDecl]) -> Result<(), CompileError> {
    for c in clocks {
        if sym.clock_by_name.contains_key(&c.name) {
            return Err(CompileError::Check(format!(
                "duplicate clock declaration '{}'",
                c.name
            )));
        }
        if sym.var_by_name.contains_key(&c.name)
            || sym.record_vars.contains_key(&c.name)
            || sym.actor_by_name.contains_key(&c.name)
        {
            return Err(CompileError::Check(format!(
                "clock '{}' conflicts with existing state variable, record, or actor of the same name",
                c.name
            )));
        }
        let ctx = format!("clock '{}'", c.name);
        let min_day = eval_const_int(sym, &c.min_day, &ctx)?;
        let max_day = eval_const_int(sym, &c.max_day, &ctx)?;
        if min_day > max_day {
            return Err(CompileError::Check(format!(
                "{ctx}: `days: {min_day}..{max_day}` must satisfy min_day <= max_day"
            )));
        }
        let slots_per_day = eval_const_int(sym, &c.slots_per_day, &ctx)?;
        if slots_per_day < 2 {
            return Err(CompileError::Check(format!(
                "{ctx}: `slots_per_day` must be >= 2, got {slots_per_day}"
            )));
        }
        let init_day = match &c.init_day {
            Some(e) => eval_const_int(sym, e, &ctx)?,
            None => min_day,
        };
        if init_day < min_day || init_day > max_day {
            return Err(CompileError::Check(format!(
                "{ctx}: `init_day` {init_day} must be in {min_day}..={max_day}"
            )));
        }
        let init_slot = match &c.init_slot {
            Some(e) => eval_const_int(sym, e, &ctx)?,
            None => 0,
        };
        if init_slot < 0 || init_slot >= slots_per_day {
            return Err(CompileError::Check(format!(
                "{ctx}: `init_slot` {init_slot} must be in 0..{}",
                slots_per_day
            )));
        }
        let fatigue_limit = match &c.fatigue_limit {
            Some(e) => {
                let lim = eval_const_int(sym, e, &ctx)?;
                if lim < 1 {
                    return Err(CompileError::Check(format!(
                        "{ctx}: `fatigue_limit` must be >= 1, got {lim}"
                    )));
                }
                Some(lim)
            }
            None => None,
        };

        let needed = if fatigue_limit.is_some() { 3 } else { 2 };
        if sym.vars.len() + needed > MAX_BITSET_BITS {
            return Err(CompileError::Check(format!(
                "at most {MAX_BITSET_BITS} state variables are supported by the BitSet256 frame mask"
            )));
        }

        // Day domain reserves `max_day + 1` as the canonical absorbing `deadline_passed` sentinel.
        let deadline_day = max_day.checked_add(1).ok_or_else(|| {
            CompileError::Check(format!("{ctx}: `max_day` overflow"))
        })?;
        let day_name = format!("{}.day", c.name);
        let day_vid = sym.vars.len() as u16;
        sym.var_by_name.insert(day_name.clone(), day_vid);
        sym.vars.push(IrVar {
            id: day_vid,
            name: day_name,
            ty: IrType::IntRange {
                lo: min_day,
                hi: deadline_day,
            },
            init: Value::Int(init_day),
            init_choices: Vec::new(),
        });

        let slot_name = format!("{}.slot", c.name);
        let slot_vid = sym.vars.len() as u16;
        sym.var_by_name.insert(slot_name.clone(), slot_vid);
        sym.vars.push(IrVar {
            id: slot_vid,
            name: slot_name,
            ty: IrType::IntRange {
                lo: 0,
                hi: slots_per_day - 1,
            },
            init: Value::Int(init_slot),
            init_choices: Vec::new(),
        });

        let fatigue_var_id = if let Some(lim) = fatigue_limit {
            let f_name = format!("{}.fatigue", c.name);
            let f_vid = sym.vars.len() as u16;
            sym.var_by_name.insert(f_name.clone(), f_vid);
            sym.vars.push(IrVar {
                id: f_vid,
                name: f_name,
                ty: IrType::IntRange { lo: 0, hi: lim },
                init: Value::Int(0),
                init_choices: Vec::new(),
            });
            Some(f_vid)
        } else {
            None
        };

        let cid = sym.clocks.len() as u16;
        sym.clock_by_name.insert(c.name.clone(), cid);
        sym.clocks.push(IrClock {
            id: cid,
            name: c.name.clone(),
            min_day,
            max_day,
            slots_per_day,
            init_day,
            init_slot,
            fatigue_limit,
            day_var_id: day_vid,
            slot_var_id: slot_vid,
            fatigue_var_id,
            line: c.line,
            source_file: c.source_file.clone(),
        });
    }
    Ok(())
}

pub(super) fn clock_deadline_passed_expr(clk: &IrClock) -> IrExpr {
    IrExpr::Binary(
        BinaryOp::Gt,
        Box::new(IrExpr::Var(clk.day_var_id)),
        Box::new(IrExpr::Const(Value::Int(clk.max_day))),
    )
}

#[derive(Clone, Copy)]
enum ClockRefKind {
    Curr,
    Primed,
    Old,
}

pub(super) fn try_lower_clock_field_access(
    sym: &SymTab,
    base: &Expr,
    field: &str,
    ctx: ExprCtx<'_>,
) -> Result<Option<(IrExpr, IrType)>, CompileError> {
    if sym.clocks.is_empty() {
        return Ok(None);
    }
    let (clk_id, ref_kind) = match base {
        Expr::PrimedIdent(name) => {
            let Some(&cid) = sym.clock_by_name.get(name) else {
                return Ok(None);
            };
            if !ctx.allow_primed {
                return Err(CompileError::Check(format!(
                    "primed clock '{name}'' is only allowed in transition_invariant or ensures"
                )));
            }
            (cid, ClockRefKind::Primed)
        }
        Expr::OldIdent(name) => {
            let Some(&cid) = sym.clock_by_name.get(name) else {
                return Ok(None);
            };
            if !ctx.allow_old {
                return Err(CompileError::Check(format!(
                    "old({name}) is only allowed inside ensures contracts"
                )));
            }
            (cid, ClockRefKind::Old)
        }
        Expr::Ident(name) => {
            let is_bound = ctx.quant_env.iter().any(|(q, _)| q == name)
                || ctx.let_env.iter().any(|(n, _, _)| n == name)
                || ctx.locals.iter().any(|(n, _)| n == name)
                || ctx.record_lets.iter().any(|(n, _, _)| n == name)
                || sym.record_vars.contains_key(name);
            if is_bound {
                return Ok(None);
            }
            let Some(&cid) = sym.clock_by_name.get(name) else {
                return Ok(None);
            };
            (cid, ClockRefKind::Curr)
        }
        _ => return Ok(None),
    };
    let clk = &sym.clocks[clk_id as usize];
    let vid = match field {
        "day" => clk.day_var_id,
        "slot" => clk.slot_var_id,
        "fatigue" => clk.fatigue_var_id.ok_or_else(|| {
            CompileError::Check(format!(
                "clock '{}' does not declare `fatigue_limit:` (no `.fatigue` field)",
                clk.name
            ))
        })?,
        _ => {
            return Err(CompileError::Check(format!(
                "clock '{}' has no field '{field}' (valid fields: `day`, `slot`{})",
                clk.name,
                if clk.fatigue_var_id.is_some() {
                    ", `fatigue`"
                } else {
                    ""
                }
            )));
        }
    };
    let ty = sym.vars[vid as usize].ty.clone();
    let ir = match ref_kind {
        ClockRefKind::Curr => IrExpr::Var(vid),
        ClockRefKind::Primed => IrExpr::PrimedVar(vid),
        ClockRefKind::Old => IrExpr::OldVar(vid),
    };
    Ok(Some((ir, ty)))
}

pub(super) fn clock_exhausted_expr(clk: &IrClock) -> Result<IrExpr, CompileError> {
    match (clk.fatigue_var_id, clk.fatigue_limit) {
        (Some(fvid), Some(lim)) => Ok(IrExpr::Binary(
            BinaryOp::Ge,
            Box::new(IrExpr::Var(fvid)),
            Box::new(IrExpr::Const(Value::Int(lim))),
        )),
        _ => Err(CompileError::Check(format!(
            "clock '{}' does not declare `fatigue_limit:` (required for `exhausted({})`)",
            clk.name, clk.name
        ))),
    }
}

pub(super) fn clock_elapsed_slots_expr(clk: &IrClock) -> (IrExpr, IrType) {
    let day_offset = IrExpr::Binary(
        BinaryOp::Sub,
        Box::new(IrExpr::Var(clk.day_var_id)),
        Box::new(IrExpr::Const(Value::Int(clk.min_day))),
    );
    let day_slots = IrExpr::Binary(
        BinaryOp::Mul,
        Box::new(day_offset),
        Box::new(IrExpr::Const(Value::Int(clk.slots_per_day))),
    );
    let expr = IrExpr::Binary(
        BinaryOp::Add,
        Box::new(day_slots),
        Box::new(IrExpr::Var(clk.slot_var_id)),
    );
    let max_elapsed = (clk.max_day - clk.min_day + 1).saturating_mul(clk.slots_per_day);
    (
        expr,
        IrType::IntRange {
            lo: 0,
            hi: max_elapsed,
        },
    )
}

/// Lowers `in_window(slot_expr, start..end)` into a half-open cyclic interval predicate:
/// - Non-wrapping (`start < end`): `slot >= start && slot < end`
/// - Midnight wrap-around (`start > end`): `slot >= start || slot < end`
pub(super) fn lower_in_window_expr(
    sym: &SymTab,
    slot: &Expr,
    start: &Expr,
    end: &Expr,
    ctx: ExprCtx<'_>,
) -> Result<(IrExpr, IrType), CompileError> {
    let (ir_slot, slot_ty) = lower_expr(sym, slot, ctx)?;
    if !is_int_type(&slot_ty) {
        return Err(CompileError::Check(format!(
            "`in_window(slot, start..end)` requires an integer slot expression, got {slot_ty:?}"
        )));
    }
    let s = eval_const_int(sym, start, "in_window start")?;
    let e = eval_const_int(sym, end, "in_window end")?;
    if s == e {
        return Err(CompileError::Check(format!(
            "`in_window(..., {s}..{e})`: degenerate empty window (start == end)"
        )));
    }
    if let IrType::IntRange { lo, hi } = slot_ty
        && lo > i64::MIN / 2
        && hi < i64::MAX / 2
        && (s < lo || s > hi || e < lo || e > hi + 1)
    {
        return Err(CompileError::Check(format!(
            "`in_window(..., {s}..{e})`: bounds outside slot domain [{lo}..{hi}] (start must be in {lo}..={hi}, end in {lo}..={})",
            hi + 1
        )));
    }
    let ge_s = IrExpr::Binary(
        BinaryOp::Ge,
        Box::new(ir_slot.clone()),
        Box::new(IrExpr::Const(Value::Int(s))),
    );
    let lt_e = IrExpr::Binary(
        BinaryOp::Lt,
        Box::new(ir_slot),
        Box::new(IrExpr::Const(Value::Int(e))),
    );
    let op = if s < e { BinaryOp::And } else { BinaryOp::Or };
    Ok((IrExpr::Binary(op, Box::new(ge_s), Box::new(lt_e)), IrType::Bool))
}

/// Builds the exact CTL formula for `rest_safe`:
/// `AG ((!unless && !deadline_passed && !exhausted) => E[ (!exhausted && !deadline_passed) U (recover || unless) ])`
pub(super) fn build_rest_safe_ctl(
    clk: &IrClock,
    unless: Option<&IrExpr>,
    recover: &IrExpr,
) -> Result<IrCtlFormula, CompileError> {
    let not_deadline = IrExpr::Unary(UnaryOp::Not, Box::new(clock_deadline_passed_expr(clk)));
    let safe_stay = if clk.fatigue_var_id.is_some() {
        let not_exh = IrExpr::Unary(UnaryOp::Not, Box::new(clock_exhausted_expr(clk)?));
        IrExpr::Binary(BinaryOp::And, Box::new(not_exh), Box::new(not_deadline))
    } else {
        not_deadline
    };

    let (premise, goal) = match unless {
        Some(u) => {
            let not_u = IrExpr::Unary(UnaryOp::Not, Box::new(u.clone()));
            let prem = IrExpr::Binary(BinaryOp::And, Box::new(not_u), Box::new(safe_stay.clone()));
            let g = IrExpr::Binary(BinaryOp::Or, Box::new(recover.clone()), Box::new(u.clone()));
            (prem, g)
        }
        None => (safe_stay.clone(), recover.clone()),
    };

    Ok(IrCtlFormula::AG(Box::new(IrCtlFormula::Implies(
        Box::new(IrCtlFormula::Atom(premise)),
        Box::new(IrCtlFormula::EU(
            Box::new(IrCtlFormula::Atom(safe_stay)),
            Box::new(IrCtlFormula::Atom(goal)),
        )),
    ))))
}

fn check_clock_delta(
    sym: &SymTab,
    clk: &IrClock,
    delta_opt: Option<&Expr>,
    default_delta: i64,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    stmt_name: &str,
) -> Result<(IrExpr, Option<i64>), CompileError> {
    let Some(de) = delta_opt else {
        return Ok((IrExpr::Const(Value::Int(default_delta)), Some(default_delta)));
    };
    let (ir_d, dty) = lower_expr(sym, de, ctx)?;
    if !is_int_type(&dty) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `{stmt_name}({}, delta)` requires integer delta, got {dty:?}",
            clk.name
        )));
    }
    let reads = ir_expr_reads_var_mask(&ir_d);
    if reads.contains(clk.day_var_id as u32) || reads.contains(clk.slot_var_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `{stmt_name}({}, delta)` delta cannot reference {}.day or {}.slot (aliasing hazard)",
            clk.name, clk.name, clk.name
        )));
    }
    let const_val = match &ir_d {
        IrExpr::Const(Value::Int(n)) => {
            if *n < 0 {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: `{stmt_name}({}, {n})` delta must be >= 0",
                    clk.name
                )));
            }
            Some(*n)
        }
        _ => None,
    };
    Ok((ir_d, const_val))
}

fn build_clock_advance_action_stmts(clk: &IrClock, delta_ir: IrExpr, const_delta: Option<i64>) -> Vec<IrActionStmt> {
    if const_delta == Some(0) {
        return Vec::new();
    }
    let mut out = Vec::new();
    if const_delta.is_none() {
        out.push(IrActionStmt::Assert(IrExpr::Binary(
            BinaryOp::Ge,
            Box::new(delta_ir.clone()),
            Box::new(IrExpr::Const(Value::Int(0))),
        )));
    }
    let not_past_deadline = IrExpr::Binary(
        BinaryOp::Le,
        Box::new(IrExpr::Var(clk.day_var_id)),
        Box::new(IrExpr::Const(Value::Int(clk.max_day))),
    );
    let inner = if const_delta == Some(1) {
        // Fast division-free rollover for `delta == 1` (compact ROBBD circuit).
        let can_inc_slot = IrExpr::Binary(
            BinaryOp::Lt,
            Box::new(IrExpr::Var(clk.slot_var_id)),
            Box::new(IrExpr::Const(Value::Int(clk.slots_per_day - 1))),
        );
        let inc_slot = vec![IrActionStmt::Assign {
            var_id: clk.slot_var_id,
            op: AssignOp::AddAssign,
            expr: IrExpr::Const(Value::Int(1)),
        }];
        let roll_day = vec![
            IrActionStmt::Assign {
                var_id: clk.day_var_id,
                op: AssignOp::AddAssign,
                expr: IrExpr::Const(Value::Int(1)),
            },
            IrActionStmt::Assign {
                var_id: clk.slot_var_id,
                op: AssignOp::Assign,
                expr: IrExpr::Const(Value::Int(0)),
            },
        ];
        vec![IrActionStmt::If {
            cond: can_inc_slot,
            then_body: inc_slot,
            else_body: roll_day,
        }]
    } else {
        // General Euclidean rollover for arbitrary `delta >= 0`.
        let total = IrExpr::Binary(
            BinaryOp::Add,
            Box::new(IrExpr::Var(clk.slot_var_id)),
            Box::new(delta_ir.clone()),
        );
        let day_inc = IrExpr::Binary(
            BinaryOp::Div,
            Box::new(total.clone()),
            Box::new(IrExpr::Const(Value::Int(clk.slots_per_day))),
        );
        let next_day = IrExpr::Binary(
            BinaryOp::Add,
            Box::new(IrExpr::Var(clk.day_var_id)),
            Box::new(day_inc),
        );
        let next_slot = IrExpr::Binary(
            BinaryOp::Rem,
            Box::new(total),
            Box::new(IrExpr::Const(Value::Int(clk.slots_per_day))),
        );
        let exceeds_deadline = IrExpr::Binary(
            BinaryOp::Gt,
            Box::new(next_day.clone()),
            Box::new(IrExpr::Const(Value::Int(clk.max_day))),
        );
        vec![IrActionStmt::If {
            cond: exceeds_deadline,
            then_body: vec![
                IrActionStmt::Assign {
                    var_id: clk.day_var_id,
                    op: AssignOp::Assign,
                    expr: IrExpr::Const(Value::Int(clk.max_day + 1)),
                },
                IrActionStmt::Assign {
                    var_id: clk.slot_var_id,
                    op: AssignOp::Assign,
                    expr: IrExpr::Const(Value::Int(0)),
                },
            ],
            else_body: vec![
                // Update day FIRST (depends on old slot), then slot!
                IrActionStmt::Assign {
                    var_id: clk.day_var_id,
                    op: AssignOp::Assign,
                    expr: next_day,
                },
                IrActionStmt::Assign {
                    var_id: clk.slot_var_id,
                    op: AssignOp::Assign,
                    expr: next_slot,
                },
            ],
        }]
    };
    out.push(IrActionStmt::If {
        cond: not_past_deadline,
        then_body: inner,
        else_body: Vec::new(),
    });
    out
}

pub(super) fn lower_tick_clock_action(
    sym: &SymTab,
    clock_name: &str,
    delta: Option<&Expr>,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
) -> Result<Vec<IrActionStmt>, CompileError> {
    let &cid = sym.clock_by_name.get(clock_name).ok_or_else(|| {
        CompileError::Check(format!("{ctx_label}: `tick({clock_name})` references unknown clock"))
    })?;
    let clk = &sym.clocks[cid as usize];
    for vid in sym.clock_var_ids(cid) {
        if !modifies_mask.contains(vid as u32) {
            return Err(CompileError::Check(format!(
                "{ctx_label}: `tick({clock_name})` mutates '{}' without listing '{clock_name}' in `modifies` (Hard-Core Invariant I3)",
                sym.vars[vid as usize].name
            )));
        }
    }
    let (delta_ir, const_delta) = check_clock_delta(sym, clk, delta, 1, ctx, ctx_label, "tick")?;
    if const_delta == Some(0) {
        return Ok(Vec::new());
    }
    let mut stmts = build_clock_advance_action_stmts(clk, delta_ir.clone(), const_delta);
    if let Some(fvid) = clk.fatigue_var_id {
        // Attach saturating fatigue update inside the `day <= max_day` branch so deadline is absorbing.
        if let Some(IrActionStmt::If { then_body, .. }) = stmts.last_mut() {
            then_body.push(IrActionStmt::Assign {
                var_id: fvid,
                op: AssignOp::SatAddAssign,
                expr: delta_ir,
            });
        }
    }
    Ok(stmts)
}

pub(super) fn lower_rest_clock_action(
    sym: &SymTab,
    clock_name: &str,
    delta: Option<&Expr>,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
) -> Result<Vec<IrActionStmt>, CompileError> {
    let &cid = sym.clock_by_name.get(clock_name).ok_or_else(|| {
        CompileError::Check(format!("{ctx_label}: `rest({clock_name})` references unknown clock"))
    })?;
    let clk = &sym.clocks[cid as usize];
    let (delta_ir, const_delta) = check_clock_delta(sym, clk, delta, 0, ctx, ctx_label, "rest")?;
    if let Some(fvid) = clk.fatigue_var_id
        && !modifies_mask.contains(fvid as u32)
    {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `rest({clock_name})` resets '{}.fatigue' without listing '{clock_name}' in `modifies` (Hard-Core Invariant I3)",
            clk.name
        )));
    }
    if const_delta != Some(0) {
        for vid in [clk.day_var_id, clk.slot_var_id] {
            if !modifies_mask.contains(vid as u32) {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: `rest({clock_name}, ...)` advances '{}' without listing '{clock_name}' in `modifies` (Hard-Core Invariant I3)",
                    sym.vars[vid as usize].name
                )));
            }
        }
    }
    let mut out = Vec::new();
    if let Some(fvid) = clk.fatigue_var_id {
        let not_past = IrExpr::Binary(
            BinaryOp::Le,
            Box::new(IrExpr::Var(clk.day_var_id)),
            Box::new(IrExpr::Const(Value::Int(clk.max_day))),
        );
        out.push(IrActionStmt::If {
            cond: not_past,
            then_body: vec![IrActionStmt::Assign {
                var_id: fvid,
                op: AssignOp::Assign,
                expr: IrExpr::Const(Value::Int(0)),
            }],
            else_body: Vec::new(),
        });
    }
    out.extend(build_clock_advance_action_stmts(clk, delta_ir, const_delta));
    Ok(out)
}

fn emit_action_stmts_as_dialogue(stmts: &[IrActionStmt], out: &mut Vec<DialogueInstr>) {
    for st in stmts {
        match st {
            IrActionStmt::Assign { var_id, op, expr } => {
                out.push(DialogueInstr::Set {
                    var_id: *var_id,
                    op: *op,
                    expr: expr.clone(),
                });
            }
            IrActionStmt::Assert(e) => {
                out.push(DialogueInstr::Assert(e.clone()));
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let jif_idx = out.len();
                out.push(DialogueInstr::JumpIfFalse {
                    cond: cond.clone(),
                    target_pc: 0,
                });
                emit_action_stmts_as_dialogue(then_body, out);
                if else_body.is_empty() {
                    let after = out.len() as u16;
                    if let DialogueInstr::JumpIfFalse { target_pc, .. } = &mut out[jif_idx] {
                        *target_pc = after;
                    }
                } else {
                    let goto_idx = out.len();
                    out.push(DialogueInstr::Goto(0));
                    let else_pc = out.len() as u16;
                    if let DialogueInstr::JumpIfFalse { target_pc, .. } = &mut out[jif_idx] {
                        *target_pc = else_pc;
                    }
                    emit_action_stmts_as_dialogue(else_body, out);
                    let after = out.len() as u16;
                    out[goto_idx] = DialogueInstr::Goto(after);
                }
            }
            _ => unreachable!("clock lowering only emits Assign, Assert, and If"),
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_tick_clock_dialogue(
    sym: &SymTab,
    node_id: u16,
    clock_name: &str,
    delta: Option<&Expr>,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<(), CompileError> {
    if sym.ambient_nodes.contains(node_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: ambient read-only dialogue node cannot mutate clock via `<<tick {clock_name}>>`"
        )));
    }
    let stmts = lower_tick_clock_action(sym, clock_name, delta, modifies_mask, ctx, ctx_label)?;
    emit_action_stmts_as_dialogue(&stmts, out);
    Ok(())
}

#[allow(clippy::too_many_arguments)]
pub(super) fn lower_rest_clock_dialogue(
    sym: &SymTab,
    node_id: u16,
    clock_name: &str,
    delta: Option<&Expr>,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<(), CompileError> {
    if sym.ambient_nodes.contains(node_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: ambient read-only dialogue node cannot mutate clock via `<<rest {clock_name}>>`"
        )));
    }
    let stmts = lower_rest_clock_action(sym, clock_name, delta, modifies_mask, ctx, ctx_label)?;
    emit_action_stmts_as_dialogue(&stmts, out);
    Ok(())
}
