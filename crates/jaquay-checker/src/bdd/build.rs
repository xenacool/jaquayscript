//! Full transition-relation construction (`SymbolicModel::build`).

use super::bv::*;
use super::layout::*;
use super::model::*;
use super::{Bdd, BddManager, FALSE, SymbolicConfig, SymbolicError, TRUE};
use jaquay_ir::{CompiledProgram, Value};
use std::collections::HashMap;

impl<'a> SymbolicModel<'a> {
    pub(crate) fn build(prog: &'a CompiledProgram, cfg: SymbolicConfig) -> Result<Self, SymbolicError> {
        let mut next_bit = 0u32;
        let mut slots = Vec::with_capacity(prog.vars.len());
        for v in &prog.vars {
            slots.push(alloc_slot(prog, &v.ty, cfg.max_int_bits, &mut next_bit)?);
        }
        let dlg = discover_dialogue_layout(prog, cfg.max_int_bits, &mut next_bit)?;
        let num_state_bits = next_bit as usize;
        let mgr = BddManager::new(cfg.max_bdd_nodes);

        let match_arm_guards: Vec<Vec<Bdd>> = prog
            .reaction_tables
            .iter()
            .map(|t| vec![FALSE; t.arms.len()])
            .collect();
        let interjection_guards = vec![FALSE; prog.interjections.len()];
        let passive_guards = vec![FALSE; prog.passive_checks.len()];
        let ambient_passive_guards = vec![FALSE; prog.passive_checks.len()];
        let passive_trans = vec![Vec::new(); prog.passive_checks.len()];
        let mut model = Self {
            prog,
            mgr,
            slots,
            dlg,
            num_state_bits,
            valid_domain: TRUE,
            init: TRUE,
            partitions: Vec::new(),
            error_bdd: FALSE,
            match_arm_guards,
            interjection_guards,
            passive_guards,
            ambient_passive_guards,
            passive_trans,
            nav_adj: None,
            nav_reach: None,
            active_dlg: None,
        };

        // 1. Build valid_domain(curr) and init(curr)
        let mut valid = TRUE;
        for slot in &model.slots.clone() {
            let sv = model.slot_valid_curr(slot)?;
            valid = model.mgr.and(valid, sv)?;
        }
        let dlg_valid = model.dialogue_valid_domain()?;
        valid = model.mgr.and(valid, dlg_valid)?;
        model.valid_domain = valid;

        let mut init_bdd = FALSE;
        for init_state in prog.initial_states() {
            let st_bdd = model.encode_concrete_state(&init_state)?;
            init_bdd = model.mgr.or(init_bdd, st_bdd)?;
        }
        model.init = init_bdd;

        let not_in_dlg = model.not_in_dialogue_bdd()?;

        // 2. Encode NavMap Move transitions
        if let Some(loc_vid) = prog.loc_var_id {
            let loc_slot = model.slots[loc_vid as usize].clone();
            let mut loc_bits = Vec::new();
            loc_slot.collect_bits(&mut loc_bits);
            let curr_vars = model.curr_state_sym_vars()?;
            let empty_locals: Vec<Value> = Vec::new();
            let empty_quants: Vec<(&str, u16)> = Vec::new();

            // Group edges by `(from, to)` so duplicate edges between the same pair form one partition.
            let mut edge_guards: HashMap<(u16, u16), Bdd> = HashMap::new();
            for e in &prog.nav_edges {
                if e.from == e.to {
                    continue;
                }
                let mut err = FALSE;
                let g = model.eval_bool_expr(
                    &e.guard,
                    &curr_vars,
                    None,
                    &curr_vars,
                    &empty_quants,
                    &empty_locals,
                    TRUE,
                    &mut err,
                )?;
                if err != FALSE {
                    let at_from = model.encode_region_eq(loc_vid, e.from)?;
                    let at_from = model.mgr.and(at_from, not_in_dlg)?;
                    let guard_err = model.mgr.and(at_from, err)?;
                    model.error_bdd = model.mgr.or(model.error_bdd, guard_err)?;
                }
                let n_err = model.mgr.not(err)?;
                let g = model.mgr.and(g, n_err)?;
                let entry = edge_guards.entry((e.from, e.to)).or_insert(FALSE);
                *entry = model.mgr.or(*entry, g)?;
            }

            let mut pairs: Vec<((u16, u16), Bdd)> = edge_guards.into_iter().collect();
            pairs.sort_by_key(|(k, _)| *k);
            for ((from, to), guard) in pairs {
                if guard == FALSE {
                    continue;
                }
                let at_from = model.encode_region_eq(loc_vid, from)?;
                let pre = model.mgr.and(at_from, guard)?;
                let pre = model.mgr.and(pre, not_in_dlg)?;
                let pre = model.mgr.and(pre, model.valid_domain)?;
                if pre == FALSE {
                    continue;
                }
                let next_loc = model.encode_slot_next_const(&loc_slot, Value::Region(to))?;
                let rel = model.mgr.and(pre, next_loc)?;
                model.push_partition(rel, &[loc_vid])?;
            }
        }

        // 3. Encode Action transitions
        let curr_vars = model.curr_state_sym_vars()?;
        for aid in 0..prog.actions.len() {
            let act = &prog.actions[aid];
            let arg_tuples = enumerate_action_arg_tuples(prog, aid as u16)?;
            for args in arg_tuples {
                let mut err = FALSE;
                let pre = if let Some(req) = act.requires_expr() {
                    model.eval_bool_expr(
                        &req,
                        &curr_vars,
                        None,
                        &curr_vars,
                        &[],
                        &args,
                        not_in_dlg,
                        &mut err,
                    )?
                } else {
                    TRUE
                };
                let pre = if err != FALSE {
                    let e_valid = model.mgr.and(err, model.valid_domain)?;
                    model.error_bdd = model.mgr.or(model.error_bdd, e_valid)?;
                    let n_err = model.mgr.not(err)?;
                    model.mgr.and(pre, n_err)?
                } else {
                    pre
                };
                let pre = model.mgr.and(pre, not_in_dlg)?;
                let pre = model.mgr.and(pre, model.valid_domain)?;
                if pre == FALSE {
                    continue;
                }

                let init_frame = SymFrame {
                    path_cond: pre,
                    vars: curr_vars.clone(),
                    locals: args,
                };
                let mut act_err = FALSE;
                let outcomes = model.exec_stmts(&act.body, vec![init_frame], &curr_vars, &mut act_err)?;
                model.error_bdd = model.mgr.or(model.error_bdd, act_err)?;

                for frame in outcomes {
                    if frame.path_cond == FALSE {
                        continue;
                    }
                    let mut cond = frame.path_cond;

                    // Frame check (`modifies_mask`)
                    for (vid, (curr_v, frame_v)) in curr_vars
                        .iter()
                        .zip(frame.vars.iter())
                        .enumerate()
                        .take(prog.vars.len())
                    {
                        let allowed = act.modifies_mask.contains(vid as u32);
                        if !allowed {
                            let same = sym_val_eq(&mut model.mgr, curr_v, frame_v)?;
                            let violated = model.mgr.not(same)?;
                            let frame_err = model.mgr.and(cond, violated)?;
                            if frame_err != FALSE {
                                model.error_bdd = model.mgr.or(model.error_bdd, frame_err)?;
                                cond = model.mgr.and(cond, same)?;
                            }
                        }
                    }
                    if cond == FALSE {
                        continue;
                    }

                    // Postcondition (`ensures`)
                    if let Some(ens) = &act.ensures {
                        let mut ens_err = FALSE;
                        let ens_ok = model.eval_bool_expr(
                            ens,
                            &frame.vars,
                            Some(&frame.vars),
                            &curr_vars,
                            &[],
                            &frame.locals,
                            cond,
                            &mut ens_err,
                        )?;
                        model.error_bdd = model.mgr.or(model.error_bdd, ens_err)?;
                        if ens_err != FALSE {
                            let n_ee = model.mgr.not(ens_err)?;
                            cond = model.mgr.and(cond, n_ee)?;
                        }
                        let n_ens = model.mgr.not(ens_ok)?;
                        let fail_ens = model.mgr.and(cond, n_ens)?;
                        model.error_bdd = model.mgr.or(model.error_bdd, fail_ens)?;
                        cond = model.mgr.and(cond, ens_ok)?;
                    }
                    if cond == FALSE {
                        continue;
                    }

                    // Identify variables actually modified by this branch to keep partition minimal!
                    let mut mod_vars = Vec::new();
                    let mut rel = cond;
                    for (vid, (curr_v, frame_v)) in curr_vars
                        .iter()
                        .zip(frame.vars.iter())
                        .enumerate()
                        .take(prog.vars.len())
                    {
                        let unchanged = sym_val_eq(&mut model.mgr, curr_v, frame_v)?;
                        if unchanged == TRUE {
                            continue;
                        }
                        mod_vars.push(vid as u16);
                        let slot = model.slots[vid].clone();
                        let eq_next = model.encode_slot_next_eq(&slot, frame_v)?;
                        rel = model.mgr.and(rel, eq_next)?;
                    }
                    if rel != FALSE {
                        model.push_partition(rel, &mod_vars)?;
                    }
                }
            }
        }

        // 4. Encode Yarn Spinner dialogue transitions (`EnterDialogue` / `ChooseDialogue`)
        model.encode_dialogue_transitions()?;

        Ok(model)
    }
}
