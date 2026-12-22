//! Symbolic Yarn dialogue stepping, `decreases:` measure checks, and transition emission.

use super::bv::*;
use super::layout::*;
use super::model::*;
use super::{Bdd, FALSE, SymbolicError, TRUE};
use jaquay_ir::{DialogueInstr, IrInlineCheckKind, IrReopenTrigger};
use jaquay_kernel::v1;
use std::collections::{HashMap, VecDeque};

mod exec;

#[derive(Clone)]
struct SymDialogueFrame {
    path_cond: Bdd,
    vars: Vec<SymVal>,
    visited_bits: Vec<Bdd>,
    once_bits: Vec<Bdd>,
    visit_counts: Vec<SymInt>,
    check_status: Vec<Option<SymInt>>,
    check_wm: Vec<Option<SymInt>>,
    check_bool_triggers: Vec<Vec<Bdd>>,
    check_int_triggers: Vec<Vec<SymInt>>,
    entry_measure: Option<SymInt>,
    saved_measures: Vec<Option<SymInt>>,
    node_id: u16,
    pc: u16,
    detour_stack: u64,
    entry_node: u16,
    entry_vars: Vec<SymVal>,
    passives_fired: Vec<u16>,
}

impl<'a> SymbolicModel<'a> {
    /// Evaluates `node_id`'s `decreases:` measure (if declared) symbolically.
    fn eval_sym_measure(
        &mut self,
        node_id: u16,
        vars: &[SymVal],
        entry_vars: &[SymVal],
        dctx: Option<&SymDialogueCtx>,
        path_cond: &mut Bdd,
    ) -> Result<Option<SymInt>, SymbolicError> {
        let Some(dexpr) = self.prog.nodes[node_id as usize].decreases.clone() else {
            return Ok(None);
        };
        let mut err = FALSE;
        let val = self.eval_expr_with_dlg(
            &dexpr, vars, None, entry_vars, &[], &[], *path_cond, &mut err, dctx,
        )?;
        if err != FALSE {
            self.error_bdd = self.mgr.or(self.error_bdd, err)?;
            let n_err = self.mgr.not(err)?;
            *path_cond = self.mgr.and(*path_cond, n_err)?;
        }
        match val {
            SymVal::Int(iv) => Ok(Some(iv)),
            _ => {
                self.error_bdd = self.mgr.or(self.error_bdd, *path_cond)?;
                *path_cond = FALSE;
                Ok(None)
            }
        }
    }

    /// Checks `decreases:` well-founded loop descent (`0 <= now < prev`) on a `<<jump>>`/`<<detour>>`
    /// edge from `frame.node_id` to `target_node`, folding any violation into `self.error_bdd`.
    fn eval_sym_loop_edge_measure(
        &mut self,
        frame: &mut SymDialogueFrame,
        target_node: u16,
    ) -> Result<Option<SymInt>, SymbolicError> {
        let dctx = SymDialogueCtx {
            visited_bits: frame.visited_bits.clone(),
            visit_counts: frame.visit_counts.clone(),
            active_node: frame.node_id,
        };
        let now = self.eval_sym_measure(
            target_node,
            &frame.vars,
            &frame.entry_vars,
            Some(&dctx),
            &mut frame.path_cond,
        )?;
        if frame.path_cond == FALSE {
            return Ok(None);
        }
        let src_group = self.prog.nodes[frame.node_id as usize].loop_group;
        let tgt_group = self.prog.nodes[target_node as usize].loop_group;
        if let Some(now_iv) = &now
            && src_group.is_some()
            && src_group == tgt_group
        {
            match &frame.entry_measure {
                None => {
                    self.error_bdd = self.mgr.or(self.error_bdd, frame.path_cond)?;
                    frame.path_cond = FALSE;
                    return Ok(None);
                }
                Some(prev_iv) => {
                    let zero = sym_int_const(0);
                    let neg = sym_int_lt(&mut self.mgr, now_iv, &zero)?;
                    let lt_prev = sym_int_lt(&mut self.mgr, now_iv, prev_iv)?;
                    let not_dec = self.mgr.not(lt_prev)?;
                    let bad = self.mgr.or(neg, not_dec)?;
                    let viol = self.mgr.and(frame.path_cond, bad)?;
                    if viol != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, viol)?;
                        let n_bad = self.mgr.not(bad)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, n_bad)?;
                    }
                }
            }
        }
        // Sanity check that `now` stays inside the inferred measure register bounds.
        if let (Some(now_iv), Some((mlo, mhi))) = (&now, self.dlg.measure_bounds) {
            let lo_c = sym_int_const(mlo);
            let hi_c = sym_int_const(mhi);
            let ge_lo = sym_int_le(&mut self.mgr, &lo_c, now_iv)?;
            let le_hi = sym_int_le(&mut self.mgr, now_iv, &hi_c)?;
            let in_b = self.mgr.and(ge_lo, le_hi)?;
            if in_b != TRUE {
                let n_ib = self.mgr.not(in_b)?;
                let ovf = self.mgr.and(frame.path_cond, n_ib)?;
                self.error_bdd = self.mgr.or(self.error_bdd, ovf)?;
                frame.path_cond = self.mgr.and(frame.path_cond, in_b)?;
            }
        }
        Ok(now)
    }
}
