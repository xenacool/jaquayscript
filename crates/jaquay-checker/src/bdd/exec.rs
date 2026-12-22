//! Symbolic execution of JaquayScript action statements over `SymFrame`s.

use super::bv::*;
use super::model::*;
use super::{Bdd, FALSE, SymbolicError, TRUE};
use jaquay_ir::{IrActionStmt, IrType, Value};
use jaquay_lang::AssignOp;

impl<'a> SymbolicModel<'a> {
    // --- Symbolic Action Statement Execution ---

    pub(super) fn exec_stmts(
        &mut self,
        stmts: &[IrActionStmt],
        mut frames: Vec<SymFrame>,
        old_vars: &[SymVal],
        errors: &mut Bdd,
    ) -> Result<Vec<SymFrame>, SymbolicError> {
        for stmt in stmts {
            let mut next_frames = Vec::new();
            for frame in frames {
                if frame.path_cond == FALSE {
                    continue;
                }
                self.exec_one_stmt(stmt, frame, old_vars, errors, &mut next_frames)?;
            }
            frames = next_frames;
            if frames.is_empty() {
                break;
            }
        }
        Ok(frames)
    }

    pub(super) fn exec_one_stmt(
        &mut self,
        stmt: &IrActionStmt,
        mut frame: SymFrame,
        old_vars: &[SymVal],
        errors: &mut Bdd,
        out: &mut Vec<SymFrame>,
    ) -> Result<(), SymbolicError> {
        match stmt {
            IrActionStmt::Assign { var_id, op, expr } => {
                let mut local_err = FALSE;
                let rhs = self.eval_expr(
                    expr,
                    &frame.vars,
                    None,
                    old_vars,
                    &[],
                    &frame.locals,
                    frame.path_cond,
                    &mut local_err,
                )?;
                if local_err != FALSE {
                    *errors = self.mgr.or(*errors, local_err)?;
                    let n_err = self.mgr.not(local_err)?;
                    frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                }
                if frame.path_cond == FALSE {
                    return Ok(());
                }
                let ty = self.prog.vars[*var_id as usize].ty.clone();
                let (next_val, in_bounds) =
                    self.combine_sym_assign(&ty, *op, &frame.vars[*var_id as usize], &rhs)?;
                if in_bounds != TRUE {
                    let n_ib = self.mgr.not(in_bounds)?;
                    let ovf = self.mgr.and(frame.path_cond, n_ib)?;
                    *errors = self.mgr.or(*errors, ovf)?;
                    frame.path_cond = self.mgr.and(frame.path_cond, in_bounds)?;
                }
                if frame.path_cond != FALSE {
                    frame.vars[*var_id as usize] = next_val;
                    out.push(frame);
                }
            }
            IrActionStmt::AssignIndex {
                var_id,
                key,
                op,
                expr,
            } => {
                let mut local_err = FALSE;
                let k_val = self.eval_expr(
                    key,
                    &frame.vars,
                    None,
                    old_vars,
                    &[],
                    &frame.locals,
                    frame.path_cond,
                    &mut local_err,
                )?;
                let rhs = self.eval_expr(
                    expr,
                    &frame.vars,
                    None,
                    old_vars,
                    &[],
                    &frame.locals,
                    frame.path_cond,
                    &mut local_err,
                )?;
                if local_err != FALSE {
                    *errors = self.mgr.or(*errors, local_err)?;
                    let n_err = self.mgr.not(local_err)?;
                    frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                }
                if frame.path_cond == FALSE {
                    return Ok(());
                }
                match (k_val, frame.vars[*var_id as usize].clone()) {
                    (
                        SymVal::Enum { bits: k_bits, .. },
                        SymVal::Map {
                            key_enum,
                            value_ty,
                            entries,
                        },
                    ) => {
                        let mut new_entries = Vec::with_capacity(entries.len());
                        let mut all_ok = TRUE;
                        for (k, cur_entry) in entries.iter().enumerate() {
                            let k_const = sym_unsigned_const(k as u64, k_bits.len());
                            let is_k = sym_unsigned_eq(&mut self.mgr, &k_bits, &k_const)?;
                            if is_k == FALSE {
                                new_entries.push(cur_entry.clone());
                                continue;
                            }
                            let (updated, in_bounds) =
                                self.combine_sym_assign(&value_ty, *op, cur_entry, &rhs)?;
                            if in_bounds != TRUE {
                                let n_ib = self.mgr.not(in_bounds)?;
                                let k_ovf = self.mgr.and(is_k, n_ib)?;
                                let ovf = self.mgr.and(frame.path_cond, k_ovf)?;
                                *errors = self.mgr.or(*errors, ovf)?;
                                let k_ok = self.mgr.implies(is_k, in_bounds)?;
                                all_ok = self.mgr.and(all_ok, k_ok)?;
                            }
                            let merged = sym_val_ite(&mut self.mgr, is_k, &updated, cur_entry)?;
                            new_entries.push(merged);
                        }
                        frame.path_cond = self.mgr.and(frame.path_cond, all_ok)?;
                        if frame.path_cond != FALSE {
                            frame.vars[*var_id as usize] = SymVal::Map {
                                key_enum,
                                value_ty,
                                entries: new_entries,
                            };
                            out.push(frame);
                        }
                    }
                    (
                        SymVal::Int(idx_int),
                        SymVal::List {
                            elem_ty,
                            max_len,
                            len,
                            elems,
                        },
                    ) => {
                        let ge0 = sym_int_le(&mut self.mgr, &sym_int_const(0), &idx_int)?;
                        let lt_len = sym_int_lt(&mut self.mgr, &idx_int, &len)?;
                        let idx_ok = self.mgr.and(ge0, lt_len)?;
                        if idx_ok != TRUE {
                            let n_ok = self.mgr.not(idx_ok)?;
                            let ovf = self.mgr.and(frame.path_cond, n_ok)?;
                            *errors = self.mgr.or(*errors, ovf)?;
                            frame.path_cond = self.mgr.and(frame.path_cond, idx_ok)?;
                        }
                        if frame.path_cond == FALSE {
                            return Ok(());
                        }
                        let mut new_elems = Vec::with_capacity(elems.len());
                        let mut all_ok = TRUE;
                        for (i, cur_e) in elems.iter().enumerate() {
                            let is_i = sym_int_eq(&mut self.mgr, &idx_int, &sym_int_const(i as i64))?;
                            if is_i == FALSE {
                                new_elems.push(cur_e.clone());
                                continue;
                            }
                            let (updated, in_bounds) =
                                self.combine_sym_assign(&elem_ty, *op, cur_e, &rhs)?;
                            if in_bounds != TRUE {
                                let n_ib = self.mgr.not(in_bounds)?;
                                let i_ovf = self.mgr.and(is_i, n_ib)?;
                                let ovf = self.mgr.and(frame.path_cond, i_ovf)?;
                                *errors = self.mgr.or(*errors, ovf)?;
                                let i_ok = self.mgr.implies(is_i, in_bounds)?;
                                all_ok = self.mgr.and(all_ok, i_ok)?;
                            }
                            new_elems.push(sym_val_ite(&mut self.mgr, is_i, &updated, cur_e)?);
                        }
                        frame.path_cond = self.mgr.and(frame.path_cond, all_ok)?;
                        if frame.path_cond != FALSE {
                            frame.vars[*var_id as usize] = SymVal::List {
                                elem_ty,
                                max_len,
                                len,
                                elems: new_elems,
                            };
                            out.push(frame);
                        }
                    }
                    _ => {
                        return Err(SymbolicError::Unsupported(
                            "unsupported target/key for index assign".into(),
                        ));
                    }
                }
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let c = self.eval_bool_expr(
                    cond,
                    &frame.vars,
                    None,
                    old_vars,
                    &[],
                    &frame.locals,
                    frame.path_cond,
                    errors,
                )?;
                let then_cond = self.mgr.and(frame.path_cond, c)?;
                let nc = self.mgr.not(c)?;
                let else_cond = self.mgr.and(frame.path_cond, nc)?;
                if then_cond != FALSE {
                    let mut tf = frame.clone();
                    tf.path_cond = then_cond;
                    let res = self.exec_stmts(then_body, vec![tf], old_vars, errors)?;
                    out.extend(res);
                }
                if else_cond != FALSE {
                    let mut ef = frame;
                    ef.path_cond = else_cond;
                    let res = self.exec_stmts(else_body, vec![ef], old_vars, errors)?;
                    out.extend(res);
                }
            }
            IrActionStmt::Nondet { branches } | IrActionStmt::MatchOutcome { arms: branches } => {
                for (_, body) in branches {
                    let res = self.exec_stmts(body, vec![frame.clone()], old_vars, errors)?;
                    out.extend(res);
                }
            }
            IrActionStmt::Choose {
                enum_id,
                is_region,
                cond,
                body,
                else_body,
                ..
            } => {
                let count = if *is_region {
                    self.prog.regions.len()
                } else {
                    self.prog.enums[*enum_id as usize].variants.len()
                };
                let mut any_witness = FALSE;
                for vid in 0..count {
                    let mut locals = frame.locals.clone();
                    locals.push(if *is_region {
                        Value::Region(vid as u16)
                    } else {
                        Value::Enum(vid as u16)
                    });
                    let c_v = if let Some(ce) = cond {
                        self.eval_bool_expr(
                            ce,
                            &frame.vars,
                            None,
                            old_vars,
                            &[],
                            &locals,
                            frame.path_cond,
                            errors,
                        )?
                    } else {
                        TRUE
                    };
                    any_witness = self.mgr.or(any_witness, c_v)?;
                    let branch_cond = self.mgr.and(frame.path_cond, c_v)?;
                    if branch_cond != FALSE {
                        let bf = SymFrame {
                            path_cond: branch_cond,
                            vars: frame.vars.clone(),
                            locals,
                        };
                        let res = self.exec_stmts(body, vec![bf], old_vars, errors)?;
                        out.extend(res);
                    }
                }
                let no_w = self.mgr.not(any_witness)?;
                let else_cond = self.mgr.and(frame.path_cond, no_w)?;
                if else_cond != FALSE {
                    if let Some(eb) = else_body {
                        let mut ef = frame;
                        ef.path_cond = else_cond;
                        let res = self.exec_stmts(eb, vec![ef], old_vars, errors)?;
                        out.extend(res);
                    } else {
                        *errors = self.mgr.or(*errors, else_cond)?;
                    }
                }
            }
            IrActionStmt::Sample {
                pool_var_id,
                enum_id,
                cond,
                body,
                else_body,
                ..
            } => {
                let count = self.prog.enums[*enum_id as usize].variants.len();
                let SymVal::Set { bits: pool_bits, .. } = frame.vars[*pool_var_id as usize].clone()
                else {
                    return Err(SymbolicError::Unsupported("sample pool is not a set".into()));
                };
                let mut any_witness = FALSE;
                for vid in 0..count {
                    let in_pool = pool_bits[vid];
                    if in_pool == FALSE {
                        continue;
                    }
                    let mut locals = frame.locals.clone();
                    locals.push(Value::Enum(vid as u16));
                    let guard_v = if let Some(ce) = cond {
                        let pre_c = self.mgr.and(frame.path_cond, in_pool)?;
                        if pre_c == FALSE {
                            FALSE
                        } else {
                            let c_e = self.eval_bool_expr(
                                ce,
                                &frame.vars,
                                None,
                                old_vars,
                                &[],
                                &locals,
                                pre_c,
                                errors,
                            )?;
                            self.mgr.and(in_pool, c_e)?
                        }
                    } else {
                        in_pool
                    };
                    any_witness = self.mgr.or(any_witness, guard_v)?;
                    let branch_cond = self.mgr.and(frame.path_cond, guard_v)?;
                    if branch_cond != FALSE {
                        let mut new_vars = frame.vars.clone();
                        let mut new_pool = pool_bits.clone();
                        new_pool[vid] = FALSE; // atomic removal without replacement!
                        new_vars[*pool_var_id as usize] = SymVal::Set {
                            enum_id: *enum_id,
                            bits: new_pool,
                        };
                        let bf = SymFrame {
                            path_cond: branch_cond,
                            vars: new_vars,
                            locals,
                        };
                        let res = self.exec_stmts(body, vec![bf], old_vars, errors)?;
                        out.extend(res);
                    }
                }
                let no_w = self.mgr.not(any_witness)?;
                let else_cond = self.mgr.and(frame.path_cond, no_w)?;
                if else_cond != FALSE {
                    if let Some(eb) = else_body {
                        let mut ef = frame;
                        ef.path_cond = else_cond;
                        let res = self.exec_stmts(eb, vec![ef], old_vars, errors)?;
                        out.extend(res);
                    } else {
                        *errors = self.mgr.or(*errors, else_cond)?;
                    }
                }
            }
            IrActionStmt::Emit { args, .. } => {
                for a in args {
                    if let jaquay_ir::IrEmitArg::Expr { expr, .. } = a {
                        let _ = self.eval_expr(
                            expr,
                            &frame.vars,
                            None,
                            old_vars,
                            &[],
                            &frame.locals,
                            frame.path_cond,
                            errors,
                        )?;
                    }
                }
                out.push(frame);
            }
            IrActionStmt::RecordMatchArm { table_id, arm_idx } => {
                let slot = &mut self.match_arm_guards[*table_id as usize][*arm_idx as usize];
                *slot = self.mgr.or(*slot, frame.path_cond)?;
                out.push(frame);
            }
            IrActionStmt::UncoveredMatch { .. } => {
                *errors = self.mgr.or(*errors, frame.path_cond)?;
            }
            IrActionStmt::Assert(e) => {
                let c = self.eval_bool_expr(
                    e,
                    &frame.vars,
                    None,
                    old_vars,
                    &[],
                    &frame.locals,
                    frame.path_cond,
                    errors,
                )?;
                let nc = self.mgr.not(c)?;
                let fail = self.mgr.and(frame.path_cond, nc)?;
                *errors = self.mgr.or(*errors, fail)?;
                frame.path_cond = self.mgr.and(frame.path_cond, c)?;
                if frame.path_cond != FALSE {
                    out.push(frame);
                }
            }
            IrActionStmt::Assume(e) => {
                let c = self.eval_bool_expr(
                    e,
                    &frame.vars,
                    None,
                    old_vars,
                    &[],
                    &frame.locals,
                    frame.path_cond,
                    errors,
                )?;
                frame.path_cond = self.mgr.and(frame.path_cond, c)?;
                if frame.path_cond != FALSE {
                    out.push(frame);
                }
            }
        }
        Ok(())
    }

    pub(super) fn combine_sym_assign(
        &mut self,
        ty: &IrType,
        op: AssignOp,
        cur: &SymVal,
        rhs: &SymVal,
    ) -> Result<(SymVal, Bdd), SymbolicError> {
        match (ty, op, cur, rhs) {
            (IrType::IntRange { lo, hi }, AssignOp::Assign, _, SymVal::Int(v)) => {
                let ge = sym_int_le(&mut self.mgr, &sym_int_const(*lo), v)?;
                let le = sym_int_le(&mut self.mgr, v, &sym_int_const(*hi))?;
                let ok = self.mgr.and(ge, le)?;
                Ok((SymVal::Int(v.clone()), ok))
            }
            (IrType::IntRange { lo, hi }, AssignOp::AddAssign, SymVal::Int(a), SymVal::Int(b)) => {
                let s = sym_int_add(&mut self.mgr, a, b)?;
                let ge = sym_int_le(&mut self.mgr, &sym_int_const(*lo), &s)?;
                let le = sym_int_le(&mut self.mgr, &s, &sym_int_const(*hi))?;
                let ok = self.mgr.and(ge, le)?;
                Ok((SymVal::Int(s), ok))
            }
            (IrType::IntRange { lo, hi }, AssignOp::SubAssign, SymVal::Int(a), SymVal::Int(b)) => {
                let d = sym_int_sub(&mut self.mgr, a, b)?;
                let ge = sym_int_le(&mut self.mgr, &sym_int_const(*lo), &d)?;
                let le = sym_int_le(&mut self.mgr, &d, &sym_int_const(*hi))?;
                let ok = self.mgr.and(ge, le)?;
                Ok((SymVal::Int(d), ok))
            }
            (IrType::IntRange { lo, hi }, AssignOp::SatAddAssign, SymVal::Int(a), SymVal::Int(b)) => {
                let s = sym_int_add(&mut self.mgr, a, b)?;
                let c = self.sym_clamp(&s, &sym_int_const(*lo), &sym_int_const(*hi))?;
                Ok((SymVal::Int(c), TRUE))
            }
            (IrType::IntRange { lo, hi }, AssignOp::SatSubAssign, SymVal::Int(a), SymVal::Int(b)) => {
                let d = sym_int_sub(&mut self.mgr, a, b)?;
                let c = self.sym_clamp(&d, &sym_int_const(*lo), &sym_int_const(*hi))?;
                Ok((SymVal::Int(c), TRUE))
            }
            (
                IrType::List { elem, max_len },
                AssignOp::Assign,
                _,
                SymVal::List { len, elems, .. },
            ) => {
                let ok = sym_int_le(&mut self.mgr, len, &sym_int_const(*max_len as i64))?;
                let zero = sym_zero_scalar(elem);
                let mut resized = Vec::with_capacity(*max_len as usize);
                for i in 0..(*max_len as usize) {
                    let active = sym_int_lt(&mut self.mgr, &sym_int_const(i as i64), len)?;
                    let src = elems.get(i).unwrap_or(&zero);
                    resized.push(sym_val_ite(&mut self.mgr, active, src, &zero)?);
                }
                Ok((
                    SymVal::List {
                        elem_ty: (**elem).clone(),
                        max_len: *max_len,
                        len: len.clone(),
                        elems: resized,
                    },
                    ok,
                ))
            }
            (_, AssignOp::Assign, _, v) => Ok((v.clone(), TRUE)),
            _ => Err(SymbolicError::Unsupported("unsupported assignment operator".into())),
        }
    }

}
