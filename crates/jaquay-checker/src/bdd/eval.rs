//! Symbolic evaluation of JaquayScript expressions, NavMap adjacency, and reachability.

use super::bv::*;
use super::layout::*;
use super::model::*;
use super::{Bdd, FALSE, SymbolicError, TRUE};
use jaquay_ir::{IrExpr, IrType, Value};
use jaquay_lang::{BinaryOp, QuantKind, UnaryOp};

impl<'a> SymbolicModel<'a> {
    // --- Symbolic Expression Evaluation ---

    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_bool_expr(
        &mut self,
        expr: &IrExpr,
        state: &[SymVal],
        post_state: Option<&[SymVal]>,
        old_vars: &[SymVal],
        quants: &[(&str, u16)],
        locals: &[Value],
        path_cond: Bdd,
        errors: &mut Bdd,
    ) -> Result<Bdd, SymbolicError> {
        match self.eval_expr(
            expr, state, post_state, old_vars, quants, locals, path_cond, errors,
        )? {
            SymVal::Bool(b) => Ok(b),
            _ => Err(SymbolicError::Unsupported("expected boolean expression".into())),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_bool_expr_with_dlg(
        &mut self,
        expr: &IrExpr,
        state: &[SymVal],
        post_state: Option<&[SymVal]>,
        old_vars: &[SymVal],
        quants: &[(&str, u16)],
        locals: &[Value],
        path_cond: Bdd,
        errors: &mut Bdd,
        dlg: Option<&SymDialogueCtx>,
    ) -> Result<Bdd, SymbolicError> {
        let prev = std::mem::replace(&mut self.active_dlg, dlg.cloned());
        let res = self.eval_bool_expr(
            expr, state, post_state, old_vars, quants, locals, path_cond, errors,
        );
        self.active_dlg = prev;
        res
    }

    pub(super) fn ensure_nav_adj(&mut self, state: &[SymVal]) -> Result<Vec<Vec<Bdd>>, SymbolicError> {
        let n = self.prog.regions.len();
        let mut adj = vec![vec![FALSE; n]; n];
        let mut err = FALSE;
        for e in &self.prog.nav_edges {
            let g = self.eval_bool_expr(&e.guard, state, None, state, &[], &[], TRUE, &mut err)?;
            adj[e.from as usize][e.to as usize] =
                self.mgr.or(adj[e.from as usize][e.to as usize], g)?;
        }
        Ok(adj)
    }

    pub(super) fn get_curr_nav_adj(&mut self) -> Result<Vec<Vec<Bdd>>, SymbolicError> {
        if let Some(adj) = &self.nav_adj {
            return Ok(adj.clone());
        }
        let curr = self.curr_state_sym_vars()?;
        let adj = self.ensure_nav_adj(&curr)?;
        self.nav_adj = Some(adj.clone());
        Ok(adj)
    }

    fn transitive_closure_bdd(
        &mut self,
        mut reach: Vec<Vec<Bdd>>,
    ) -> Result<Vec<Vec<Bdd>>, SymbolicError> {
        let n = reach.len();
        for (i, row) in reach.iter_mut().enumerate() {
            row[i] = TRUE;
        }
        for k in 0..n {
            let row_k = reach[k].clone();
            for row_i in &mut reach {
                let ik = row_i[k];
                if ik == FALSE {
                    continue;
                }
                for (cell, &kj) in row_i.iter_mut().zip(row_k.iter()) {
                    if kj == FALSE {
                        continue;
                    }
                    let via = self.mgr.and(ik, kj)?;
                    *cell = self.mgr.or(*cell, via)?;
                }
            }
        }
        Ok(reach)
    }

    fn compute_nav_reach_for(&mut self, state: &[SymVal]) -> Result<Vec<Vec<Bdd>>, SymbolicError> {
        let n = self.prog.regions.len();
        if n > 64 {
            return Err(SymbolicError::Unsupported(format!(
                "symbolic navmap reachability supports <= 64 regions (got {n})"
            )));
        }
        let adj = self.ensure_nav_adj(state)?;
        self.transitive_closure_bdd(adj)
    }

    pub(super) fn get_curr_nav_reach(&mut self) -> Result<Vec<Vec<Bdd>>, SymbolicError> {
        if let Some(reach) = &self.nav_reach {
            return Ok(reach.clone());
        }
        let n = self.prog.regions.len();
        if n > 64 {
            return Err(SymbolicError::Unsupported(format!(
                "symbolic navmap reachability supports <= 64 regions (got {n})"
            )));
        }
        let adj = self.get_curr_nav_adj()?;
        let reach = self.transitive_closure_bdd(adj)?;
        self.nav_reach = Some(reach.clone());
        Ok(reach)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_expr_with_dlg(
        &mut self,
        expr: &IrExpr,
        state: &[SymVal],
        post_state: Option<&[SymVal]>,
        old_vars: &[SymVal],
        quants: &[(&str, u16)],
        locals: &[Value],
        path_cond: Bdd,
        errors: &mut Bdd,
        dlg: Option<&SymDialogueCtx>,
    ) -> Result<SymVal, SymbolicError> {
        let prev = std::mem::replace(&mut self.active_dlg, dlg.cloned());
        let res = self.eval_expr(
            expr, state, post_state, old_vars, quants, locals, path_cond, errors,
        );
        self.active_dlg = prev;
        res
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn eval_expr(
        &mut self,
        expr: &IrExpr,
        state: &[SymVal],
        post_state: Option<&[SymVal]>,
        old_vars: &[SymVal],
        quants: &[(&str, u16)],
        locals: &[Value],
        path_cond: Bdd,
        errors: &mut Bdd,
    ) -> Result<SymVal, SymbolicError> {
        match expr {
            IrExpr::Const(v) => Ok(self.const_to_sym(*v)),
            IrExpr::Var(id) => Ok(state[*id as usize].clone()),
            IrExpr::PrimedVar(id) => {
                let ps = post_state.unwrap_or(state);
                Ok(ps[*id as usize].clone())
            }
            IrExpr::OldVar(id) => Ok(old_vars[*id as usize].clone()),
            IrExpr::QuantVar(name) => {
                for &(k, vid) in quants.iter().rev() {
                    if k == name {
                        return Ok(SymVal::Enum {
                            enum_id: 0,
                            bits: sym_unsigned_const(vid as u64, 6),
                        });
                    }
                }
                Err(SymbolicError::Unsupported(format!("unbound quantifier var '{name}'")))
            }
            IrExpr::Local(idx) => {
                let v = locals.get(*idx as usize).copied().ok_or_else(|| {
                    SymbolicError::Unsupported(format!("unbound local #{idx}"))
                })?;
                Ok(self.const_to_sym(v))
            }
            IrExpr::At(region_id) => {
                let Some(loc_vid) = self.prog.loc_var_id else {
                    return Ok(SymVal::Bool(FALSE));
                };
                let SymVal::Region { bits } = &state[loc_vid as usize] else {
                    return Ok(SymVal::Bool(FALSE));
                };
                let target = sym_unsigned_const(*region_id as u64, bits.len());
                Ok(SymVal::Bool(sym_unsigned_eq(&mut self.mgr, bits, &target)?))
            }
            IrExpr::Adjacent(u, v) => {
                let adj = self.ensure_nav_adj(state)?;
                Ok(SymVal::Bool(adj[*u as usize][*v as usize]))
            }
            IrExpr::Reachable(u, v) => {
                // Compute transitive closure over `state` (reusing cached curr reach if possible).
                let reach = if post_state.is_none() && self.is_curr_state_slice(state) {
                    self.get_curr_nav_reach()?
                } else {
                    self.compute_nav_reach_for(state)?
                };
                Ok(SymVal::Bool(reach[*u as usize][*v as usize]))
            }
            IrExpr::CanReach(target) => {
                let Some(loc_vid) = self.prog.loc_var_id else {
                    return Ok(SymVal::Bool(FALSE));
                };
                let reach = if post_state.is_none() && self.is_curr_state_slice(state) {
                    self.get_curr_nav_reach()?
                } else {
                    self.compute_nav_reach_for(state)?
                };
                let SymVal::Region { bits } = &state[loc_vid as usize] else {
                    return Ok(SymVal::Bool(FALSE));
                };
                let mut acc = FALSE;
                for (r, row) in reach.iter().enumerate() {
                    let can = row[*target as usize];
                    if can == FALSE {
                        continue;
                    }
                    let target_r = sym_unsigned_const(r as u64, bits.len());
                    let at_r = sym_unsigned_eq(&mut self.mgr, bits, &target_r)?;
                    let term = self.mgr.and(at_r, can)?;
                    acc = self.mgr.or(acc, term)?;
                }
                Ok(SymVal::Bool(acc))
            }
            IrExpr::Visited(nid) => {
                if let Some(&tidx) = self.dlg.tracked_node_index.get(nid) {
                    let b = match &self.active_dlg {
                        Some(d) => d.visited_bits[tidx],
                        None => self.mgr.var(2 * self.dlg.visited_bits[tidx])?,
                    };
                    Ok(SymVal::Bool(b))
                } else {
                    Ok(SymVal::Bool(FALSE))
                }
            }
            IrExpr::AtNode(nid) => match &self.active_dlg {
                Some(d) => Ok(SymVal::Bool(if d.active_node == *nid { TRUE } else { FALSE })),
                None => Ok(SymVal::Bool(self.at_node_curr_bdd(*nid)?)),
            },
            IrExpr::InDialogue => match &self.active_dlg {
                Some(_) => Ok(SymVal::Bool(TRUE)),
                None => Ok(SymVal::Bool(self.in_dialogue_bdd()?)),
            },
            IrExpr::VisitCount(nid) => {
                if let Some(&cidx) = self.dlg.counted_node_index.get(nid) {
                    let iv = match &self.active_dlg {
                        Some(d) => d.visit_counts[cidx].clone(),
                        None => {
                            let slot = self.dlg.visit_count_slots[cidx].clone();
                            match self.slot_to_curr_sym(&slot)? {
                                SymVal::Int(iv) => iv,
                                _ => unreachable!(),
                            }
                        }
                    };
                    Ok(SymVal::Int(iv))
                } else {
                    Ok(SymVal::Int(sym_int_const(0)))
                }
            }
            IrExpr::Enabled(aid) => {
                if self.active_dlg.is_some() {
                    return Ok(SymVal::Bool(FALSE));
                }
                let not_in_dlg = self.not_in_dialogue_bdd()?;
                let act = &self.prog.actions[*aid as usize];
                let tuples = enumerate_action_arg_tuples(self.prog, *aid)?;
                let Some(req) = act.requires_expr() else {
                    let ok = if tuples.is_empty() { FALSE } else { not_in_dlg };
                    return Ok(SymVal::Bool(ok));
                };
                let mut acc = FALSE;
                for args in tuples {
                    let r = self.eval_bool_expr(
                        &req, state, post_state, old_vars, &[], &args, path_cond, errors,
                    )?;
                    acc = self.mgr.or(acc, r)?;
                    if acc == TRUE {
                        break;
                    }
                }
                let gated = self.mgr.and(not_in_dlg, acc)?;
                Ok(SymVal::Bool(gated))
            }
            IrExpr::Unary(op, inner) => {
                let v = self.eval_expr(
                    inner, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?;
                match (op, v) {
                    (UnaryOp::Not, SymVal::Bool(b)) => Ok(SymVal::Bool(self.mgr.not(b)?)),
                    (UnaryOp::Neg, SymVal::Int(n)) => Ok(SymVal::Int(sym_int_neg(&mut self.mgr, &n)?)),
                    (UnaryOp::Abs, SymVal::Int(n)) => {
                        let neg_bit = *n.bits.last().unwrap_or(&FALSE);
                        let neg_n = sym_int_neg(&mut self.mgr, &n)?;
                        Ok(SymVal::Int(sym_int_ite(&mut self.mgr, neg_bit, &neg_n, &n)?))
                    }
                    _ => Err(SymbolicError::Unsupported("invalid unary op".into())),
                }
            }
            IrExpr::Binary(op, lhs, rhs) => {
                // Short-circuit boolean operators for error-guard accuracy (`a && b` only errors
                // on `b` when `a` holds!).
                match op {
                    BinaryOp::And => {
                        let a = self.eval_bool_expr(
                            lhs, state, post_state, old_vars, quants, locals, path_cond, errors,
                        )?;
                        let rhs_pc = self.mgr.and(path_cond, a)?;
                        if rhs_pc == FALSE {
                            return Ok(SymVal::Bool(FALSE));
                        }
                        let b = self.eval_bool_expr(
                            rhs, state, post_state, old_vars, quants, locals, rhs_pc, errors,
                        )?;
                        return Ok(SymVal::Bool(self.mgr.and(a, b)?));
                    }
                    BinaryOp::Or => {
                        let a = self.eval_bool_expr(
                            lhs, state, post_state, old_vars, quants, locals, path_cond, errors,
                        )?;
                        let na = self.mgr.not(a)?;
                        let rhs_pc = self.mgr.and(path_cond, na)?;
                        if rhs_pc == FALSE {
                            return Ok(SymVal::Bool(TRUE));
                        }
                        let b = self.eval_bool_expr(
                            rhs, state, post_state, old_vars, quants, locals, rhs_pc, errors,
                        )?;
                        return Ok(SymVal::Bool(self.mgr.or(a, b)?));
                    }
                    BinaryOp::Implies => {
                        let a = self.eval_bool_expr(
                            lhs, state, post_state, old_vars, quants, locals, path_cond, errors,
                        )?;
                        let rhs_pc = self.mgr.and(path_cond, a)?;
                        if rhs_pc == FALSE {
                            return Ok(SymVal::Bool(TRUE));
                        }
                        let b = self.eval_bool_expr(
                            rhs, state, post_state, old_vars, quants, locals, rhs_pc, errors,
                        )?;
                        return Ok(SymVal::Bool(self.mgr.implies(a, b)?));
                    }
                    _ => {}
                }
                let l = self.eval_expr(
                    lhs, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?;
                let r = self.eval_expr(
                    rhs, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?;
                match (op, l, r) {
                    (BinaryOp::Xor, SymVal::Bool(a), SymVal::Bool(b)) => {
                        Ok(SymVal::Bool(self.mgr.xor(a, b)?))
                    }
                    (BinaryOp::Iff, SymVal::Bool(a), SymVal::Bool(b)) => {
                        Ok(SymVal::Bool(self.mgr.iff(a, b)?))
                    }
                    (BinaryOp::Eq, a, b) => Ok(SymVal::Bool(sym_val_eq(&mut self.mgr, &a, &b)?)),
                    (BinaryOp::Ne, a, b) => {
                        let eq = sym_val_eq(&mut self.mgr, &a, &b)?;
                        Ok(SymVal::Bool(self.mgr.not(eq)?))
                    }
                    (BinaryOp::Lt, SymVal::Int(a), SymVal::Int(b)) => {
                        Ok(SymVal::Bool(sym_int_lt(&mut self.mgr, &a, &b)?))
                    }
                    (BinaryOp::Le, SymVal::Int(a), SymVal::Int(b)) => {
                        Ok(SymVal::Bool(sym_int_le(&mut self.mgr, &a, &b)?))
                    }
                    (BinaryOp::Gt, SymVal::Int(a), SymVal::Int(b)) => {
                        Ok(SymVal::Bool(sym_int_lt(&mut self.mgr, &b, &a)?))
                    }
                    (BinaryOp::Ge, SymVal::Int(a), SymVal::Int(b)) => {
                        Ok(SymVal::Bool(sym_int_le(&mut self.mgr, &b, &a)?))
                    }
                    (
                        op @ (BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge),
                        SymVal::Enum { bits: mut a, .. },
                        SymVal::Enum { bits: mut b, .. },
                    ) => {
                        a.push(FALSE);
                        b.push(FALSE);
                        let sa = SymInt { bits: a };
                        let sb = SymInt { bits: b };
                        let res = match op {
                            BinaryOp::Lt => sym_int_lt(&mut self.mgr, &sa, &sb)?,
                            BinaryOp::Le => sym_int_le(&mut self.mgr, &sa, &sb)?,
                            BinaryOp::Gt => sym_int_lt(&mut self.mgr, &sb, &sa)?,
                            BinaryOp::Ge => sym_int_le(&mut self.mgr, &sb, &sa)?,
                            _ => unreachable!(),
                        };
                        Ok(SymVal::Bool(res))
                    }
                    (BinaryOp::Add, SymVal::Int(a), SymVal::Int(b)) => {
                        Ok(SymVal::Int(sym_int_add(&mut self.mgr, &a, &b)?))
                    }
                    (BinaryOp::Sub, SymVal::Int(a), SymVal::Int(b)) => {
                        Ok(SymVal::Int(sym_int_sub(&mut self.mgr, &a, &b)?))
                    }
                    (BinaryOp::Mul, SymVal::Int(a), SymVal::Int(b)) => {
                        Ok(SymVal::Int(sym_int_mul(&mut self.mgr, &a, &b)?))
                    }
                    (BinaryOp::Div, SymVal::Int(a), SymVal::Int(b)) => {
                        let (q, _, dz) = sym_int_divmod(&mut self.mgr, &a, &b)?;
                        let err = self.mgr.and(path_cond, dz)?;
                        *errors = self.mgr.or(*errors, err)?;
                        Ok(SymVal::Int(q))
                    }
                    (BinaryOp::Rem, SymVal::Int(a), SymVal::Int(b)) => {
                        let (_, rem, dz) = sym_int_divmod(&mut self.mgr, &a, &b)?;
                        let err = self.mgr.and(path_cond, dz)?;
                        *errors = self.mgr.or(*errors, err)?;
                        Ok(SymVal::Int(rem))
                    }
                    (BinaryOp::In, SymVal::Enum { bits: elem, .. }, SymVal::Set { bits: set_bits, .. })
                    | (BinaryOp::In, SymVal::Region { bits: elem }, SymVal::Set { bits: set_bits, .. }) => {
                        let mut acc = FALSE;
                        for (k, &sb) in set_bits.iter().enumerate() {
                            if sb == FALSE {
                                continue;
                            }
                            let kc = sym_unsigned_const(k as u64, elem.len());
                            let eq = sym_unsigned_eq(&mut self.mgr, &elem, &kc)?;
                            let term = self.mgr.and(eq, sb)?;
                            acc = self.mgr.or(acc, term)?;
                        }
                        Ok(SymVal::Bool(acc))
                    }
                    (BinaryOp::NotIn, SymVal::Enum { bits: elem, .. }, SymVal::Set { bits: set_bits, .. })
                    | (BinaryOp::NotIn, SymVal::Region { bits: elem }, SymVal::Set { bits: set_bits, .. }) => {
                        let mut acc = FALSE;
                        for (k, &sb) in set_bits.iter().enumerate() {
                            if sb == FALSE {
                                continue;
                            }
                            let kc = sym_unsigned_const(k as u64, elem.len());
                            let eq = sym_unsigned_eq(&mut self.mgr, &elem, &kc)?;
                            let term = self.mgr.and(eq, sb)?;
                            acc = self.mgr.or(acc, term)?;
                        }
                        Ok(SymVal::Bool(self.mgr.not(acc)?))
                    }
                    (BinaryOp::Union, SymVal::Set { enum_id, bits: a }, SymVal::Set { bits: b, .. }) => {
                        let w = a.len().max(b.len());
                        let mut bits = Vec::with_capacity(w);
                        for i in 0..w {
                            let ba = a.get(i).copied().unwrap_or(FALSE);
                            let bb = b.get(i).copied().unwrap_or(FALSE);
                            bits.push(self.mgr.or(ba, bb)?);
                        }
                        Ok(SymVal::Set { enum_id, bits })
                    }
                    (BinaryOp::Intersect, SymVal::Set { enum_id, bits: a }, SymVal::Set { bits: b, .. }) => {
                        let w = a.len().max(b.len());
                        let mut bits = Vec::with_capacity(w);
                        for i in 0..w {
                            let ba = a.get(i).copied().unwrap_or(FALSE);
                            let bb = b.get(i).copied().unwrap_or(FALSE);
                            bits.push(self.mgr.and(ba, bb)?);
                        }
                        Ok(SymVal::Set { enum_id, bits })
                    }
                    (BinaryOp::Diff, SymVal::Set { enum_id, bits: a }, SymVal::Set { bits: b, .. }) => {
                        let w = a.len().max(b.len());
                        let mut bits = Vec::with_capacity(w);
                        for i in 0..w {
                            let ba = a.get(i).copied().unwrap_or(FALSE);
                            let bb = b.get(i).copied().unwrap_or(FALSE);
                            let nb = self.mgr.not(bb)?;
                            bits.push(self.mgr.and(ba, nb)?);
                        }
                        Ok(SymVal::Set { enum_id, bits })
                    }
                    (BinaryOp::Subset, SymVal::Set { bits: a, .. }, SymVal::Set { bits: b, .. }) => {
                        let w = a.len().max(b.len());
                        let mut acc = TRUE;
                        for i in 0..w {
                            let ba = a.get(i).copied().unwrap_or(FALSE);
                            let bb = b.get(i).copied().unwrap_or(FALSE);
                            let imp = self.mgr.implies(ba, bb)?;
                            acc = self.mgr.and(acc, imp)?;
                        }
                        Ok(SymVal::Bool(acc))
                    }
                    _ => Err(SymbolicError::Unsupported(format!("unsupported binary op {op:?}"))),
                }
            }
            IrExpr::Min(a, b) => {
                let SymVal::Int(xa) = self.eval_expr(
                    a, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int min".into()));
                };
                let SymVal::Int(xb) = self.eval_expr(
                    b, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int min".into()));
                };
                let lt = sym_int_lt(&mut self.mgr, &xa, &xb)?;
                Ok(SymVal::Int(sym_int_ite(&mut self.mgr, lt, &xa, &xb)?))
            }
            IrExpr::Max(a, b) => {
                let SymVal::Int(xa) = self.eval_expr(
                    a, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int max".into()));
                };
                let SymVal::Int(xb) = self.eval_expr(
                    b, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int max".into()));
                };
                let gt = sym_int_lt(&mut self.mgr, &xb, &xa)?;
                Ok(SymVal::Int(sym_int_ite(&mut self.mgr, gt, &xa, &xb)?))
            }
            IrExpr::Clamp(x, lo, hi) => {
                let SymVal::Int(vx) = self.eval_expr(
                    x, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int clamp".into()));
                };
                let SymVal::Int(vlo) = self.eval_expr(
                    lo, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int clamp".into()));
                };
                let SymVal::Int(vhi) = self.eval_expr(
                    hi, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int clamp".into()));
                };
                Ok(SymVal::Int(self.sym_clamp(&vx, &vlo, &vhi)?))
            }
            IrExpr::Card(s) => {
                let SymVal::Set { bits, .. } = self.eval_expr(
                    s, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-set card".into()));
                };
                let mut acc = sym_int_const(0);
                for &b in &bits {
                    if b == FALSE {
                        continue;
                    }
                    let one_bit = sym_int_from_unsigned(&[b]);
                    acc = sym_int_add(&mut self.mgr, &acc, &one_bit)?;
                }
                Ok(SymVal::Int(acc))
            }
            IrExpr::IsEmpty(s) => match self.eval_expr(
                s, state, post_state, old_vars, quants, locals, path_cond, errors,
            )? {
                SymVal::Set { bits, .. } => {
                    let mut any = FALSE;
                    for &b in &bits {
                        any = self.mgr.or(any, b)?;
                    }
                    Ok(SymVal::Bool(self.mgr.not(any)?))
                }
                SymVal::List { len, .. } => {
                    Ok(SymVal::Bool(sym_int_eq(&mut self.mgr, &len, &sym_int_const(0))?))
                }
                _ => Err(SymbolicError::Unsupported("non-set/list is_empty".into())),
            },
            IrExpr::SetOf(elems) => {
                let max_width = self
                    .prog
                    .enums
                    .iter()
                    .map(|e| e.variants.len())
                    .max()
                    .unwrap_or(0)
                    .max(self.prog.regions.len());
                let mut bits = vec![FALSE; max_width];
                for e in elems {
                    let eb = match self.eval_expr(
                        e, state, post_state, old_vars, quants, locals, path_cond, errors,
                    )? {
                        SymVal::Enum { bits: eb, .. } | SymVal::Region { bits: eb } => eb,
                        _ => {
                            return Err(SymbolicError::Unsupported(
                                "non-enum/region element in set literal".into(),
                            ));
                        }
                    };
                    for (k, slot_bit) in bits.iter_mut().enumerate() {
                        let kc = sym_unsigned_const(k as u64, eb.len());
                        let eq = sym_unsigned_eq(&mut self.mgr, &eb, &kc)?;
                        *slot_bit = self.mgr.or(*slot_bit, eq)?;
                    }
                }
                Ok(SymVal::Set { enum_id: 0, bits })
            }
            IrExpr::MapLit { value_ty, entries } => {
                let mut sym_entries = Vec::with_capacity(entries.len());
                for e in entries {
                    let v = self.eval_expr(
                        e, state, post_state, old_vars, quants, locals, path_cond, errors,
                    )?;
                    if let (IrType::IntRange { lo, hi }, SymVal::Int(iv)) = (value_ty, &v) {
                        let ge = sym_int_le(&mut self.mgr, &sym_int_const(*lo), iv)?;
                        let le = sym_int_le(&mut self.mgr, iv, &sym_int_const(*hi))?;
                        let ok = self.mgr.and(ge, le)?;
                        let nok = self.mgr.not(ok)?;
                        let ovf = self.mgr.and(path_cond, nok)?;
                        *errors = self.mgr.or(*errors, ovf)?;
                    }
                    sym_entries.push(v);
                }
                Ok(SymVal::Map {
                    key_enum: 0,
                    value_ty: value_ty.clone(),
                    entries: sym_entries,
                })
            }
            IrExpr::Index { map, key, .. } => {
                let SymVal::Map { entries, .. } = self.eval_expr(
                    map, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-map index".into()));
                };
                let SymVal::Enum { bits: k_bits, .. } = self.eval_expr(
                    key, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-enum map index".into()));
                };
                let mut acc = entries[0].clone();
                for (k, entry) in entries.iter().enumerate().skip(1) {
                    let kc = sym_unsigned_const(k as u64, k_bits.len());
                    let is_k = sym_unsigned_eq(&mut self.mgr, &k_bits, &kc)?;
                    acc = sym_val_ite(&mut self.mgr, is_k, entry, &acc)?;
                }
                Ok(acc)
            }
            IrExpr::MapUpdate {
                value_ty,
                map,
                key,
                value,
            } => {
                let SymVal::Map {
                    key_enum,
                    entries,
                    ..
                } = self.eval_expr(
                    map, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-map update".into()));
                };
                let SymVal::Enum { bits: k_bits, .. } = self.eval_expr(
                    key, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-enum map update key".into()));
                };
                let new_v = self.eval_expr(
                    value, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?;
                if let (IrType::IntRange { lo, hi }, SymVal::Int(iv)) = (value_ty, &new_v) {
                    let ge = sym_int_le(&mut self.mgr, &sym_int_const(*lo), iv)?;
                    let le = sym_int_le(&mut self.mgr, iv, &sym_int_const(*hi))?;
                    let ok = self.mgr.and(ge, le)?;
                    let nok = self.mgr.not(ok)?;
                    let ovf = self.mgr.and(path_cond, nok)?;
                    *errors = self.mgr.or(*errors, ovf)?;
                }
                let mut out_entries = Vec::with_capacity(entries.len());
                for (k, entry) in entries.iter().enumerate() {
                    let kc = sym_unsigned_const(k as u64, k_bits.len());
                    let is_k = sym_unsigned_eq(&mut self.mgr, &k_bits, &kc)?;
                    out_entries.push(sym_val_ite(&mut self.mgr, is_k, &new_v, entry)?);
                }
                Ok(SymVal::Map {
                    key_enum,
                    value_ty: value_ty.clone(),
                    entries: out_entries,
                })
            }
            IrExpr::Quantifier {
                kind,
                var,
                enum_id,
                body,
            } => {
                let count = self.prog.enums[*enum_id as usize].variants.len();
                let mut qbuf = quants.to_vec();
                qbuf.push((var.as_str(), 0));
                let idx = qbuf.len() - 1;
                match kind {
                    QuantKind::Forall => {
                        let mut acc = TRUE;
                        for vid in 0..count {
                            qbuf[idx].1 = vid as u16;
                            let h = self.eval_bool_expr(
                                body, state, post_state, old_vars, &qbuf, locals, path_cond, errors,
                            )?;
                            acc = self.mgr.and(acc, h)?;
                        }
                        Ok(SymVal::Bool(acc))
                    }
                    QuantKind::Exists => {
                        let mut acc = FALSE;
                        for vid in 0..count {
                            qbuf[idx].1 = vid as u16;
                            let h = self.eval_bool_expr(
                                body, state, post_state, old_vars, &qbuf, locals, path_cond, errors,
                            )?;
                            acc = self.mgr.or(acc, h)?;
                        }
                        Ok(SymVal::Bool(acc))
                    }
                    QuantKind::Count => {
                        let mut acc = sym_int_const(0);
                        for vid in 0..count {
                            qbuf[idx].1 = vid as u16;
                            let h = self.eval_bool_expr(
                                body, state, post_state, old_vars, &qbuf, locals, path_cond, errors,
                            )?;
                            let one = sym_int_from_unsigned(&[h]);
                            acc = sym_int_add(&mut self.mgr, &acc, &one)?;
                        }
                        Ok(SymVal::Int(acc))
                    }
                }
            }
            IrExpr::SetFilter {
                var,
                enum_id,
                set,
                pred,
            } => {
                let SymVal::Set { bits: src_bits, .. } = self.eval_expr(
                    set, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-set input in filter()".into()));
                };
                let count = self.prog.enums[*enum_id as usize].variants.len();
                let mut out_bits = vec![FALSE; count];
                let mut qbuf = quants.to_vec();
                qbuf.push((var.as_str(), 0));
                let idx = qbuf.len() - 1;
                for (vid, out_slot) in out_bits.iter_mut().enumerate().take(count) {
                    let in_s = src_bits.get(vid).copied().unwrap_or(FALSE);
                    if in_s == FALSE {
                        continue;
                    }
                    qbuf[idx].1 = vid as u16;
                    let elem_pc = self.mgr.and(path_cond, in_s)?;
                    let p = self.eval_bool_expr(
                        pred, state, post_state, old_vars, &qbuf, locals, elem_pc, errors,
                    )?;
                    *out_slot = self.mgr.and(in_s, p)?;
                }
                Ok(SymVal::Set {
                    enum_id: *enum_id,
                    bits: out_bits,
                })
            }
            IrExpr::Sum {
                var,
                enum_id,
                set,
                body,
            } => {
                let src_bits = match set {
                    Some(s) => match self.eval_expr(
                        s, state, post_state, old_vars, quants, locals, path_cond, errors,
                    )? {
                        SymVal::Set { bits, .. } => Some(bits),
                        _ => return Err(SymbolicError::Unsupported("non-set input in sum()".into())),
                    },
                    None => None,
                };
                let count = self.prog.enums[*enum_id as usize].variants.len();
                let mut acc = sym_int_const(0);
                let mut qbuf = quants.to_vec();
                qbuf.push((var.as_str(), 0));
                let idx = qbuf.len() - 1;
                for vid in 0..count {
                    let in_s = match &src_bits {
                        Some(b) => b.get(vid).copied().unwrap_or(FALSE),
                        None => TRUE,
                    };
                    if in_s == FALSE {
                        continue;
                    }
                    qbuf[idx].1 = vid as u16;
                    let elem_pc = self.mgr.and(path_cond, in_s)?;
                    let SymVal::Int(val) = self.eval_expr(
                        body, state, post_state, old_vars, &qbuf, locals, elem_pc, errors,
                    )?
                    else {
                        return Err(SymbolicError::Unsupported("non-int body in sum()".into()));
                    };
                    let term = sym_int_ite(&mut self.mgr, in_s, &val, &sym_int_const(0))?;
                    acc = sym_int_add(&mut self.mgr, &acc, &term)?;
                }
                Ok(SymVal::Int(acc))
            }
            IrExpr::If {
                cond,
                then_br,
                else_br,
            } => {
                let c = self.eval_bool_expr(
                    cond, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?;
                let then_pc = self.mgr.and(path_cond, c)?;
                let nc = self.mgr.not(c)?;
                let else_pc = self.mgr.and(path_cond, nc)?;
                if then_pc == FALSE {
                    return self.eval_expr(
                        else_br, state, post_state, old_vars, quants, locals, else_pc, errors,
                    );
                }
                if else_pc == FALSE {
                    return self.eval_expr(
                        then_br, state, post_state, old_vars, quants, locals, then_pc, errors,
                    );
                }
                let tv = self.eval_expr(
                    then_br, state, post_state, old_vars, quants, locals, then_pc, errors,
                )?;
                let ev = self.eval_expr(
                    else_br, state, post_state, old_vars, quants, locals, else_pc, errors,
                )?;
                sym_val_ite(&mut self.mgr, c, &tv, &ev)
            }
            IrExpr::Match {
                scrutinee,
                arms,
                default,
            } => {
                let s = self.eval_expr(
                    scrutinee, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?;
                let mut matched_so_far = FALSE;
                let mut acc: Option<SymVal> = None;
                for (pat, body) in arms {
                    let pv = self.const_to_sym(*pat);
                    let eq = sym_val_eq(&mut self.mgr, &s, &pv)?;
                    let not_prev = self.mgr.not(matched_so_far)?;
                    let arm_cond = self.mgr.and(eq, not_prev)?;
                    let arm_pc = self.mgr.and(path_cond, arm_cond)?;
                    matched_so_far = self.mgr.or(matched_so_far, eq)?;
                    if arm_pc == FALSE {
                        continue;
                    }
                    let bv = self.eval_expr(
                        body, state, post_state, old_vars, quants, locals, arm_pc, errors,
                    )?;
                    acc = Some(match acc {
                        None => bv,
                        Some(prev) => sym_val_ite(&mut self.mgr, arm_cond, &bv, &prev)?,
                    });
                }
                if let Some(def) = default {
                    let not_prev = self.mgr.not(matched_so_far)?;
                    let def_pc = self.mgr.and(path_cond, not_prev)?;
                    if def_pc != FALSE {
                        let dv = self.eval_expr(
                            def, state, post_state, old_vars, quants, locals, def_pc, errors,
                        )?;
                        acc = Some(match acc {
                            None => dv,
                            Some(prev) => sym_val_ite(&mut self.mgr, not_prev, &dv, &prev)?,
                        });
                    }
                }
                acc.ok_or_else(|| SymbolicError::Unsupported("empty match expression".into()))
            }
            IrExpr::ListLit {
                elem_ty,
                max_len,
                elems,
            } => {
                if elems.len() > *max_len as usize {
                    *errors = self.mgr.or(*errors, path_cond)?;
                }
                let mut sym_elems = Vec::with_capacity(*max_len as usize);
                for e in elems {
                    let v = self.eval_expr(
                        e, state, post_state, old_vars, quants, locals, path_cond, errors,
                    )?;
                    if let (IrType::IntRange { lo, hi }, SymVal::Int(iv)) = (elem_ty, &v) {
                        let ge = sym_int_le(&mut self.mgr, &sym_int_const(*lo), iv)?;
                        let le = sym_int_le(&mut self.mgr, iv, &sym_int_const(*hi))?;
                        let ok = self.mgr.and(ge, le)?;
                        let nok = self.mgr.not(ok)?;
                        let ovf = self.mgr.and(path_cond, nok)?;
                        *errors = self.mgr.or(*errors, ovf)?;
                    }
                    sym_elems.push(v);
                }
                let zero = sym_zero_scalar(elem_ty);
                while sym_elems.len() < *max_len as usize {
                    sym_elems.push(zero.clone());
                }
                Ok(SymVal::List {
                    elem_ty: elem_ty.clone(),
                    max_len: *max_len,
                    len: sym_int_const(elems.len() as i64),
                    elems: sym_elems,
                })
            }
            IrExpr::ListLen(list) => {
                let SymVal::List { len, .. } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in len()".into()));
                };
                Ok(SymVal::Int(len))
            }
            IrExpr::ListHead { elem_ty, list } => {
                let SymVal::List { len, elems, .. } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in head()".into()));
                };
                let is_empty = sym_int_eq(&mut self.mgr, &len, &sym_int_const(0))?;
                let err = self.mgr.and(path_cond, is_empty)?;
                *errors = self.mgr.or(*errors, err)?;
                Ok(elems.into_iter().next().unwrap_or_else(|| sym_zero_scalar(elem_ty)))
            }
            IrExpr::ListLast { elem_ty, list } => {
                let SymVal::List { len, elems, .. } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in last()".into()));
                };
                let is_empty = sym_int_eq(&mut self.mgr, &len, &sym_int_const(0))?;
                let err = self.mgr.and(path_cond, is_empty)?;
                *errors = self.mgr.or(*errors, err)?;
                let last_idx = sym_int_sub(&mut self.mgr, &len, &sym_int_const(1))?;
                let mut acc = sym_zero_scalar(elem_ty);
                for (i, e) in elems.iter().enumerate() {
                    let is_i = sym_int_eq(&mut self.mgr, &last_idx, &sym_int_const(i as i64))?;
                    acc = sym_val_ite(&mut self.mgr, is_i, e, &acc)?;
                }
                Ok(acc)
            }
            IrExpr::ListTail(list) => {
                let SymVal::List {
                    elem_ty,
                    max_len,
                    len,
                    elems,
                } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in tail()".into()));
                };
                let is_empty = sym_int_eq(&mut self.mgr, &len, &sym_int_const(0))?;
                let err = self.mgr.and(path_cond, is_empty)?;
                *errors = self.mgr.or(*errors, err)?;
                let new_len = sym_int_sub(&mut self.mgr, &len, &sym_int_const(1))?;
                let new_len = sym_int_ite(&mut self.mgr, is_empty, &sym_int_const(0), &new_len)?;
                let zero = sym_zero_scalar(&elem_ty);
                let mut next_elems = Vec::with_capacity(max_len as usize);
                for i in 0..(max_len as usize) {
                    let shifted = elems.get(i + 1).unwrap_or(&zero);
                    let active = sym_int_lt(&mut self.mgr, &sym_int_const(i as i64), &new_len)?;
                    next_elems.push(sym_val_ite(&mut self.mgr, active, shifted, &zero)?);
                }
                Ok(SymVal::List {
                    elem_ty,
                    max_len,
                    len: new_len,
                    elems: next_elems,
                })
            }
            IrExpr::ListPop(list) => {
                let SymVal::List {
                    elem_ty,
                    max_len,
                    len,
                    elems,
                } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in pop()".into()));
                };
                let is_empty = sym_int_eq(&mut self.mgr, &len, &sym_int_const(0))?;
                let err = self.mgr.and(path_cond, is_empty)?;
                *errors = self.mgr.or(*errors, err)?;
                let new_len = sym_int_sub(&mut self.mgr, &len, &sym_int_const(1))?;
                let new_len = sym_int_ite(&mut self.mgr, is_empty, &sym_int_const(0), &new_len)?;
                let zero = sym_zero_scalar(&elem_ty);
                let mut next_elems = Vec::with_capacity(max_len as usize);
                for i in 0..(max_len as usize) {
                    let cur = elems.get(i).unwrap_or(&zero);
                    let active = sym_int_lt(&mut self.mgr, &sym_int_const(i as i64), &new_len)?;
                    next_elems.push(sym_val_ite(&mut self.mgr, active, cur, &zero)?);
                }
                Ok(SymVal::List {
                    elem_ty,
                    max_len,
                    len: new_len,
                    elems: next_elems,
                })
            }
            IrExpr::ListNth {
                elem_ty,
                list,
                index,
            } => {
                let SymVal::List { len, elems, .. } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in nth()".into()));
                };
                let SymVal::Int(idx) = self.eval_expr(
                    index, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int index in nth()".into()));
                };
                let ge0 = sym_int_le(&mut self.mgr, &sym_int_const(0), &idx)?;
                let lt_len = sym_int_lt(&mut self.mgr, &idx, &len)?;
                let in_b = self.mgr.and(ge0, lt_len)?;
                let oob = self.mgr.not(in_b)?;
                let err = self.mgr.and(path_cond, oob)?;
                *errors = self.mgr.or(*errors, err)?;
                let mut acc = sym_zero_scalar(elem_ty);
                for (i, e) in elems.iter().enumerate() {
                    let is_i = sym_int_eq(&mut self.mgr, &idx, &sym_int_const(i as i64))?;
                    acc = sym_val_ite(&mut self.mgr, is_i, e, &acc)?;
                }
                Ok(acc)
            }
            IrExpr::ListAppend {
                elem_ty,
                max_len,
                list,
                elem,
            } => {
                let SymVal::List { len, elems, .. } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in append()".into()));
                };
                let val = self.eval_expr(
                    elem, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?;
                let has_room = sym_int_lt(&mut self.mgr, &len, &sym_int_const(*max_len as i64))?;
                let full = self.mgr.not(has_room)?;
                let full_err = self.mgr.and(path_cond, full)?;
                *errors = self.mgr.or(*errors, full_err)?;
                if let (IrType::IntRange { lo, hi }, SymVal::Int(iv)) = (elem_ty, &val) {
                    let ge = sym_int_le(&mut self.mgr, &sym_int_const(*lo), iv)?;
                    let le = sym_int_le(&mut self.mgr, iv, &sym_int_const(*hi))?;
                    let ok = self.mgr.and(ge, le)?;
                    let nok = self.mgr.not(ok)?;
                    let ovf = self.mgr.and(path_cond, nok)?;
                    *errors = self.mgr.or(*errors, ovf)?;
                }
                let new_len_plus = sym_int_add(&mut self.mgr, &len, &sym_int_const(1))?;
                let new_len = sym_int_ite(&mut self.mgr, has_room, &new_len_plus, &len)?;
                let zero = sym_zero_scalar(elem_ty);
                let mut next_elems = Vec::with_capacity(*max_len as usize);
                for i in 0..(*max_len as usize) {
                    let is_end = sym_int_eq(&mut self.mgr, &len, &sym_int_const(i as i64))?;
                    let cur = elems.get(i).unwrap_or(&zero);
                    let placed = sym_val_ite(&mut self.mgr, is_end, &val, cur)?;
                    let active = sym_int_lt(&mut self.mgr, &sym_int_const(i as i64), &new_len)?;
                    next_elems.push(sym_val_ite(&mut self.mgr, active, &placed, &zero)?);
                }
                Ok(SymVal::List {
                    elem_ty: elem_ty.clone(),
                    max_len: *max_len,
                    len: new_len,
                    elems: next_elems,
                })
            }
            IrExpr::ListSlice { list, lo, hi } => {
                let SymVal::List {
                    elem_ty,
                    max_len,
                    len,
                    elems,
                } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in slice()".into()));
                };
                let SymVal::Int(vlo) = self.eval_expr(
                    lo, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int lo in slice()".into()));
                };
                let SymVal::Int(vhi) = self.eval_expr(
                    hi, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-int hi in slice()".into()));
                };
                let ge0 = sym_int_le(&mut self.mgr, &sym_int_const(0), &vlo)?;
                let lo_le_hi = sym_int_le(&mut self.mgr, &vlo, &vhi)?;
                let hi_le_len = sym_int_le(&mut self.mgr, &vhi, &len)?;
                let ok1 = self.mgr.and(ge0, lo_le_hi)?;
                let ok = self.mgr.and(ok1, hi_le_len)?;
                let oob = self.mgr.not(ok)?;
                let err = self.mgr.and(path_cond, oob)?;
                *errors = self.mgr.or(*errors, err)?;
                let diff = sym_int_sub(&mut self.mgr, &vhi, &vlo)?;
                let new_len = sym_int_ite(&mut self.mgr, ok, &diff, &sym_int_const(0))?;
                let zero = sym_zero_scalar(&elem_ty);
                let mut next_elems = Vec::with_capacity(max_len as usize);
                for i in 0..(max_len as usize) {
                    let src_idx = sym_int_add(&mut self.mgr, &vlo, &sym_int_const(i as i64))?;
                    let mut picked = zero.clone();
                    for (j, e) in elems.iter().enumerate() {
                        let is_j = sym_int_eq(&mut self.mgr, &src_idx, &sym_int_const(j as i64))?;
                        picked = sym_val_ite(&mut self.mgr, is_j, e, &picked)?;
                    }
                    let active = sym_int_lt(&mut self.mgr, &sym_int_const(i as i64), &new_len)?;
                    next_elems.push(sym_val_ite(&mut self.mgr, active, &picked, &zero)?);
                }
                Ok(SymVal::List {
                    elem_ty,
                    max_len,
                    len: new_len,
                    elems: next_elems,
                })
            }
            IrExpr::ListContains { list, elem, .. } => {
                let SymVal::List { len, elems, .. } = self.eval_expr(
                    list, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?
                else {
                    return Err(SymbolicError::Unsupported("non-list in contains()".into()));
                };
                let target = self.eval_expr(
                    elem, state, post_state, old_vars, quants, locals, path_cond, errors,
                )?;
                let mut found = FALSE;
                for (i, e) in elems.iter().enumerate() {
                    let active = sym_int_lt(&mut self.mgr, &sym_int_const(i as i64), &len)?;
                    let eq = sym_val_eq(&mut self.mgr, e, &target)?;
                    let hit = self.mgr.and(active, eq)?;
                    found = self.mgr.or(found, hit)?;
                }
                Ok(SymVal::Bool(found))
            }
        }
    }

    pub(super) fn is_curr_state_slice(&self, state: &[SymVal]) -> bool {
        // Quick structural check: used only to reuse cached `nav_reach`.
        for (s, slot) in state.iter().zip(self.slots.iter()) {
            match (s, slot) {
                (SymVal::Bool(b), SlotLayout::Bool { bit }) => {
                    if *b <= TRUE || self.mgr.node_var(*b) != 2 * bit {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }

    pub(super) fn const_to_sym(&self, v: Value) -> SymVal {
        match v {
            Value::Bool(b) => SymVal::Bool(if b { TRUE } else { FALSE }),
            Value::Int(n) => SymVal::Int(sym_int_const(n)),
            Value::Enum(e) => SymVal::Enum {
                enum_id: 0,
                bits: sym_unsigned_const(e as u64, 8),
            },
            Value::Region(r) => SymVal::Region {
                bits: sym_unsigned_const(r as u64, 8),
            },
            Value::Set(mask) => {
                let highest_bit = mask.iter_ones().last().map_or(0, |b| b as usize + 1);
                let width = self
                    .prog
                    .enums
                    .iter()
                    .map(|e| e.variants.len())
                    .max()
                    .unwrap_or(0)
                    .max(self.prog.regions.len())
                    .max(highest_bit);
                let bits = (0..width)
                    .map(|i| if mask.contains(i as u32) { TRUE } else { FALSE })
                    .collect();
                SymVal::Set { enum_id: 0, bits }
            }
            Value::Map(_) | Value::List { .. } => SymVal::Int(sym_int_const(0)),
        }
    }

    pub(super) fn sym_clamp(
        &mut self,
        x: &SymInt,
        lo: &SymInt,
        hi: &SymInt,
    ) -> Result<SymInt, SymbolicError> {
        let lt_lo = sym_int_lt(&mut self.mgr, x, lo)?;
        let x1 = sym_int_ite(&mut self.mgr, lt_lo, lo, x)?;
        let gt_hi = sym_int_lt(&mut self.mgr, hi, &x1)?;
        sym_int_ite(&mut self.mgr, gt_hi, hi, &x1)
    }
}
