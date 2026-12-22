//! Symbolic Yarn dialogue stepping, ambient verification, and transition-partition emission.

use super::*;
use jaquay_ir::MAX_DIALOGUE_STEPS_PER_TURN;

impl<'a> SymbolicModel<'a> {
    pub(in crate::bdd) fn encode_dialogue_transitions(&mut self) -> Result<(), SymbolicError> {
        if self.prog.nodes.is_empty() {
            return Ok(());
        }
        let curr_vars = self.curr_state_sym_vars()?;
        let curr_visited = self.curr_visited_bdds()?;
        let curr_once = self.curr_once_bdds()?;
        let curr_vc = self.curr_visit_count_syms()?;
        let curr_chk = self.curr_check_lock_syms()?;
        let (curr_measure, curr_saved_measures) = self.curr_measure_syms()?;
        let not_in_dlg = self.not_in_dialogue_bdd()?;

        // 1. EnterDialogue transitions for every non-ambient location-bound node.
        //    (`ambient` nodes are statically read-only and verified post-reachability at zero bit cost.)
        for nid in 0..self.prog.nodes.len() {
            let node = &self.prog.nodes[nid];
            if node.ambient {
                continue;
            }
            let Some(loc_r) = node.location else {
                continue;
            };
            let Some(loc_vid) = self.prog.loc_var_id else {
                continue;
            };
            let at_loc = self.encode_region_eq(loc_vid, loc_r)?;
            let mut pre = self.mgr.and(not_in_dlg, at_loc)?;
            pre = self.mgr.and(pre, self.valid_domain)?;
            if pre == FALSE {
                continue;
            }
            if let Some(req) = node.requires_expr() {
                let mut err = FALSE;
                let r_ok = self.eval_bool_expr(
                    &req,
                    &curr_vars,
                    None,
                    &curr_vars,
                    &[],
                    &[],
                    pre,
                    &mut err,
                )?;
                if err != FALSE {
                    self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                    let n_err = self.mgr.not(err)?;
                    pre = self.mgr.and(pre, n_err)?;
                }
                pre = self.mgr.and(pre, r_ok)?;
            }
            if pre == FALSE {
                continue;
            }

            let node_id = node.id;
            let entry_measure =
                self.eval_sym_measure(node_id, &curr_vars, &curr_vars, None, &mut pre)?;
            if pre == FALSE {
                continue;
            }
            let mut frame = SymDialogueFrame {
                path_cond: pre,
                vars: curr_vars.clone(),
                visited_bits: curr_visited.clone(),
                once_bits: curr_once.clone(),
                visit_counts: curr_vc.clone(),
                check_status: curr_chk.statuses.clone(),
                check_wm: curr_chk.wms.clone(),
                check_bool_triggers: curr_chk.bool_triggers.clone(),
                check_int_triggers: curr_chk.int_triggers.clone(),
                entry_measure,
                saved_measures: Vec::new(),
                node_id,
                pc: 0,
                detour_stack: 0,
                entry_node: node_id,
                entry_vars: curr_vars.clone(),
                passives_fired: Vec::new(),
            };
            self.mark_sym_visit(&mut frame, node_id)?;
            let outcomes = self.advance_sym_dialogue(frame)?;
            for (end_frame, next_pause_id) in outcomes {
                self.emit_dialogue_partition(
                    &curr_vars,
                    &curr_visited,
                    &curr_once,
                    &curr_vc,
                    &curr_chk,
                    curr_measure.as_ref(),
                    &curr_saved_measures,
                    false,
                    &end_frame,
                    next_pause_id,
                )?;
            }
        }

        // 2. ChooseDialogue transitions for every statically reachable Choice pause point.
        let pause_points = self.dlg.pause_points.clone();
        let entry_var_ids = self.dlg.entry_vars.clone();
        let entry_var_slots = self.dlg.entry_var_slots.clone();
        let mut curr_entry_syms = Vec::with_capacity(entry_var_slots.len());
        for s in &entry_var_slots {
            curr_entry_syms.push(self.slot_to_curr_sym(s)?);
        }
        let mut restored_entry_vars = curr_vars.clone();
        for (&vid, sym) in entry_var_ids.iter().zip(curr_entry_syms.iter()) {
            restored_entry_vars[vid as usize] = sym.clone();
        }

        for (idx, pp) in pause_points.iter().enumerate() {
            let pause_id = idx + 1;
            let at_pause = self.encode_dialogue_id_eq(pause_id, false)?;
            let at_pause = self.mgr.and(at_pause, self.valid_domain)?;
            if at_pause == FALSE {
                continue;
            }
            let options = match self.prog.nodes[pp.node_id as usize]
                .instrs
                .get(pp.pc as usize)
            {
                Some(DialogueInstr::Choice { options }) => options.clone(),
                _ => continue,
            };

            let dctx = SymDialogueCtx {
                visited_bits: curr_visited.clone(),
                visit_counts: curr_vc.clone(),
                active_node: pp.node_id,
            };

            let callers = detour_stack_caller_nodes(pp.detour_stack);
            let restored_entry_measure = if self.prog.nodes[pp.node_id as usize].decreases.is_some()
            {
                curr_measure.clone()
            } else {
                None
            };
            let restored_saved_measures: Vec<Option<SymInt>> = callers
                .iter()
                .enumerate()
                .map(|(d, &cn)| {
                    if self.prog.nodes[cn as usize].decreases.is_some() {
                        curr_saved_measures.get(d).cloned()
                    } else {
                        None
                    }
                })
                .collect();

            for opt in options {
                let mut pre = at_pause;
                if let Some(bit) = opt.once_bit {
                    let already = curr_once[bit as usize];
                    let not_used = self.mgr.not(already)?;
                    pre = self.mgr.and(pre, not_used)?;
                }
                if pre == FALSE {
                    continue;
                }
                if let Some(cid) = opt.check_id {
                    let kind = self.prog.inline_checks[cid as usize].kind.clone();
                    match kind {
                        IrInlineCheckKind::Passive => {}
                        IrInlineCheckKind::Red => {
                            let st = curr_chk.statuses[cid as usize].as_ref().unwrap();
                            let zero = sym_int_const(0);
                            let is_open = sym_int_eq(&mut self.mgr, st, &zero)?;
                            pre = self.mgr.and(pre, is_open)?;
                        }
                        IrInlineCheckKind::White {
                            watermark,
                            reopen_triggers,
                        } => {
                            let st = curr_chk.statuses[cid as usize].as_ref().unwrap();
                            let locked_wm = curr_chk.wms[cid as usize].as_ref().unwrap();
                            let zero = sym_int_const(0);
                            let two = sym_int_const(2);
                            let is_open = sym_int_eq(&mut self.mgr, st, &zero)?;
                            let is_locked = sym_int_eq(&mut self.mgr, st, &two)?;
                            let mut err = FALSE;
                            let cur_wm_val = self.eval_expr_with_dlg(
                                &watermark,
                                &curr_vars,
                                None,
                                &restored_entry_vars,
                                &[],
                                &[],
                                pre,
                                &mut err,
                                Some(&dctx),
                            )?;
                            if err != FALSE {
                                self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                                let n_err = self.mgr.not(err)?;
                                pre = self.mgr.and(pre, n_err)?;
                            }
                            let mut trig_cond = match cur_wm_val {
                                SymVal::Int(cur_wm) => sym_int_lt(&mut self.mgr, locked_wm, &cur_wm)?,
                                _ => {
                                    self.error_bdd = self.mgr.or(self.error_bdd, pre)?;
                                    FALSE
                                }
                            };
                            let mut b_idx = 0usize;
                            let mut i_idx = 0usize;
                            for tr in &reopen_triggers {
                                match tr {
                                    IrReopenTrigger::Bool(expr) => {
                                        let mut terr = FALSE;
                                        let cur_b = self.eval_bool_expr_with_dlg(
                                            expr,
                                            &curr_vars,
                                            None,
                                            &restored_entry_vars,
                                            &[],
                                            &[],
                                            pre,
                                            &mut terr,
                                            Some(&dctx),
                                        )?;
                                        if terr != FALSE {
                                            self.error_bdd = self.mgr.or(self.error_bdd, terr)?;
                                            let n_err = self.mgr.not(terr)?;
                                            pre = self.mgr.and(pre, n_err)?;
                                        }
                                        let locked_b = curr_chk.bool_triggers[cid as usize][b_idx];
                                        let was_false = self.mgr.not(locked_b)?;
                                        let gained = self.mgr.and(was_false, cur_b)?;
                                        trig_cond = self.mgr.or(trig_cond, gained)?;
                                        b_idx += 1;
                                    }
                                    IrReopenTrigger::Int(expr) => {
                                        let mut terr = FALSE;
                                        let cur_v = self.eval_expr_with_dlg(
                                            expr,
                                            &curr_vars,
                                            None,
                                            &restored_entry_vars,
                                            &[],
                                            &[],
                                            pre,
                                            &mut terr,
                                            Some(&dctx),
                                        )?;
                                        if terr != FALSE {
                                            self.error_bdd = self.mgr.or(self.error_bdd, terr)?;
                                            let n_err = self.mgr.not(terr)?;
                                            pre = self.mgr.and(pre, n_err)?;
                                        }
                                        let locked_i = &curr_chk.int_triggers[cid as usize][i_idx];
                                        let gt = match cur_v {
                                            SymVal::Int(cur_i) => {
                                                sym_int_lt(&mut self.mgr, locked_i, &cur_i)?
                                            }
                                            _ => {
                                                self.error_bdd = self.mgr.or(self.error_bdd, pre)?;
                                                FALSE
                                            }
                                        };
                                        trig_cond = self.mgr.or(trig_cond, gt)?;
                                        i_idx += 1;
                                    }
                                }
                            }
                            let reopened = self.mgr.and(is_locked, trig_cond)?;
                            let allowed = self.mgr.or(is_open, reopened)?;
                            pre = self.mgr.and(pre, allowed)?;
                        }
                    }
                }
                if pre == FALSE {
                    continue;
                }
                if let Some(cond) = &opt.cond {
                    let mut err = FALSE;
                    let c_ok = self.eval_bool_expr_with_dlg(
                        cond,
                        &curr_vars,
                        None,
                        &restored_entry_vars,
                        &[],
                        &[],
                        pre,
                        &mut err,
                        Some(&dctx),
                    )?;
                    if err != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                        let n_err = self.mgr.not(err)?;
                        pre = self.mgr.and(pre, n_err)?;
                    }
                    pre = self.mgr.and(pre, c_ok)?;
                }
                if pre == FALSE {
                    continue;
                }

                let mut next_once = curr_once.clone();
                if let Some(bit) = opt.once_bit {
                    next_once[bit as usize] = TRUE;
                }
                let frame = SymDialogueFrame {
                    path_cond: pre,
                    vars: curr_vars.clone(),
                    visited_bits: curr_visited.clone(),
                    once_bits: next_once,
                    visit_counts: curr_vc.clone(),
                    check_status: curr_chk.statuses.clone(),
                    check_wm: curr_chk.wms.clone(),
                    check_bool_triggers: curr_chk.bool_triggers.clone(),
                    check_int_triggers: curr_chk.int_triggers.clone(),
                    entry_measure: restored_entry_measure.clone(),
                    saved_measures: restored_saved_measures.clone(),
                    node_id: pp.node_id,
                    pc: opt.target_pc,
                    detour_stack: pp.detour_stack,
                    entry_node: pp.entry_node,
                    entry_vars: restored_entry_vars.clone(),
                    passives_fired: Vec::new(),
                };
                let outcomes = self.advance_sym_dialogue(frame)?;
                for (end_frame, next_pause_id) in outcomes {
                    self.emit_dialogue_partition(
                        &curr_vars,
                        &curr_visited,
                        &curr_once,
                        &curr_vc,
                        &curr_chk,
                        curr_measure.as_ref(),
                        &curr_saved_measures,
                        true,
                        &end_frame,
                        next_pause_id,
                    )?;
                }
            }
        }

        Ok(())
    }

    /// Post-reachability zero-state-cost symbolic verification for `ambient` read-only nodes.
    ///
    /// Explores every location-bound `ambient` node from `reached & not_in_dlg & at_loc & req`
    /// using a local `(node_id, pc, detour_stack) -> Bdd` fixpoint without allocating any global
    /// BDD state bits. Updates `self.match_arm_guards` for dead-arm detection and returns the BDD
    /// of reachable non-dialogue states from which an ambient dialogue can trigger a runtime
    /// violation (`UncoveredMatch`, `DivByZero`, `Assert`, `DecreasesFailed`, etc.).
    pub(crate) fn verify_ambient_nodes_symbolic(
        &mut self,
        reached: Bdd,
    ) -> Result<Bdd, SymbolicError> {
        let ambient_entries: Vec<u16> = self
            .prog
            .nodes
            .iter()
            .filter(|n| n.ambient && n.location.is_some())
            .map(|n| n.id)
            .collect();
        if ambient_entries.is_empty() {
            return Ok(FALSE);
        }
        let Some(loc_vid) = self.prog.loc_var_id else {
            return Ok(FALSE);
        };

        let orig_error = self.error_bdd;
        self.error_bdd = FALSE;

        let curr_vars = self.curr_state_sym_vars()?;
        let curr_visited = self.curr_visited_bdds()?;
        let curr_once = self.curr_once_bdds()?;
        let curr_vc = self.curr_visit_count_syms()?;
        let curr_chk = self.curr_check_lock_syms()?;
        let not_in_dlg = self.not_in_dialogue_bdd()?;

        let mut result: Result<(), SymbolicError> = Ok(());
        'entries: for entry_nid in ambient_entries {
            let loc_r = match self.prog.nodes[entry_nid as usize].location {
                Some(r) => r,
                None => continue,
            };
            let at_loc = match self.encode_region_eq(loc_vid, loc_r) {
                Ok(b) => b,
                Err(e) => {
                    result = Err(e);
                    break 'entries;
                }
            };
            let mut pre = match self.mgr.and(reached, not_in_dlg) {
                Ok(b) => b,
                Err(e) => {
                    result = Err(e);
                    break 'entries;
                }
            };
            pre = match self.mgr.and(pre, at_loc) {
                Ok(b) => b,
                Err(e) => {
                    result = Err(e);
                    break 'entries;
                }
            };
            pre = match self.mgr.and(pre, self.valid_domain) {
                Ok(b) => b,
                Err(e) => {
                    result = Err(e);
                    break 'entries;
                }
            };
            if pre == FALSE {
                continue;
            }
            if let Some(req) = self.prog.nodes[entry_nid as usize].requires_expr() {
                let mut err = FALSE;
                let r_ok = match self.eval_bool_expr(
                    &req,
                    &curr_vars,
                    None,
                    &curr_vars,
                    &[],
                    &[],
                    pre,
                    &mut err,
                ) {
                    Ok(b) => b,
                    Err(e) => {
                        result = Err(e);
                        break 'entries;
                    }
                };
                if err != FALSE {
                    match self.mgr.or(self.error_bdd, err) {
                        Ok(b) => self.error_bdd = b,
                        Err(e) => {
                            result = Err(e);
                            break 'entries;
                        }
                    }
                    let n_err = match self.mgr.not(err) {
                        Ok(b) => b,
                        Err(e) => {
                            result = Err(e);
                            break 'entries;
                        }
                    };
                    pre = match self.mgr.and(pre, n_err) {
                        Ok(b) => b,
                        Err(e) => {
                            result = Err(e);
                            break 'entries;
                        }
                    };
                }
                pre = match self.mgr.and(pre, r_ok) {
                    Ok(b) => b,
                    Err(e) => {
                        result = Err(e);
                        break 'entries;
                    }
                };
            }
            if pre == FALSE {
                continue;
            }
            let entry_measure = match self.eval_sym_measure(
                entry_nid,
                &curr_vars,
                &curr_vars,
                None,
                &mut pre,
            ) {
                Ok(m) => m,
                Err(e) => {
                    result = Err(e);
                    break 'entries;
                }
            };
            if pre == FALSE {
                continue;
            }

            let mut seen_pauses: HashMap<(u16, u16, u64), Bdd> = HashMap::new();
            let mut pending: VecDeque<(u16, u16, u64, Bdd)> = VecDeque::new();

            let start_frame = SymDialogueFrame {
                path_cond: pre,
                vars: curr_vars.clone(),
                visited_bits: curr_visited.clone(),
                once_bits: curr_once.clone(),
                visit_counts: curr_vc.clone(),
                check_status: curr_chk.statuses.clone(),
                check_wm: curr_chk.wms.clone(),
                check_bool_triggers: curr_chk.bool_triggers.clone(),
                check_int_triggers: curr_chk.int_triggers.clone(),
                entry_measure,
                saved_measures: Vec::new(),
                node_id: entry_nid,
                pc: 0,
                detour_stack: 0,
                entry_node: entry_nid,
                entry_vars: curr_vars.clone(),
                passives_fired: Vec::new(),
            };
            let initial_outcomes = match self.advance_sym_dialogue_inner(start_frame, true) {
                Ok(v) => v,
                Err(e) => {
                    result = Err(e);
                    break 'entries;
                }
            };
            for (end_frame, pause_opt) in initial_outcomes {
                if pause_opt.is_some() && end_frame.path_cond != FALSE {
                    let key = (end_frame.node_id, end_frame.pc, end_frame.detour_stack);
                    let prev = seen_pauses.get(&key).copied().unwrap_or(FALSE);
                    let not_prev = match self.mgr.not(prev) {
                        Ok(b) => b,
                        Err(e) => {
                            result = Err(e);
                            break 'entries;
                        }
                    };
                    let fresh = match self.mgr.and(end_frame.path_cond, not_prev) {
                        Ok(b) => b,
                        Err(e) => {
                            result = Err(e);
                            break 'entries;
                        }
                    };
                    if fresh != FALSE {
                        let merged = match self.mgr.or(prev, fresh) {
                            Ok(b) => b,
                            Err(e) => {
                                result = Err(e);
                                break 'entries;
                            }
                        };
                        seen_pauses.insert(key, merged);
                        pending.push_back((key.0, key.1, key.2, fresh));
                    }
                }
            }

            while let Some((p_nid, p_pc, p_ds, p_cond)) = pending.pop_front() {
                let options = match self.prog.nodes[p_nid as usize].instrs.get(p_pc as usize) {
                    Some(DialogueInstr::Choice { options }) => options.clone(),
                    _ => continue,
                };
                let dctx = SymDialogueCtx {
                    visited_bits: curr_visited.clone(),
                    visit_counts: curr_vc.clone(),
                    active_node: p_nid,
                };
                for opt in options {
                    let mut opt_pre = p_cond;
                    if let Some(cond) = &opt.cond {
                        let mut err = FALSE;
                        let c_ok = match self.eval_bool_expr_with_dlg(
                            cond,
                            &curr_vars,
                            None,
                            &curr_vars,
                            &[],
                            &[],
                            opt_pre,
                            &mut err,
                            Some(&dctx),
                        ) {
                            Ok(b) => b,
                            Err(e) => {
                                result = Err(e);
                                break 'entries;
                            }
                        };
                        if err != FALSE {
                            match self.mgr.or(self.error_bdd, err) {
                                Ok(b) => self.error_bdd = b,
                                Err(e) => {
                                    result = Err(e);
                                    break 'entries;
                                }
                            }
                            let n_err = match self.mgr.not(err) {
                                Ok(b) => b,
                                Err(e) => {
                                    result = Err(e);
                                    break 'entries;
                                }
                            };
                            opt_pre = match self.mgr.and(opt_pre, n_err) {
                                Ok(b) => b,
                                Err(e) => {
                                    result = Err(e);
                                    break 'entries;
                                }
                            };
                        }
                        opt_pre = match self.mgr.and(opt_pre, c_ok) {
                            Ok(b) => b,
                            Err(e) => {
                                result = Err(e);
                                break 'entries;
                            }
                        };
                    }
                    if opt_pre == FALSE {
                        continue;
                    }
                    let frame = SymDialogueFrame {
                        path_cond: opt_pre,
                        vars: curr_vars.clone(),
                        visited_bits: curr_visited.clone(),
                        once_bits: curr_once.clone(),
                        visit_counts: curr_vc.clone(),
                        check_status: curr_chk.statuses.clone(),
                        check_wm: curr_chk.wms.clone(),
                        check_bool_triggers: curr_chk.bool_triggers.clone(),
                        check_int_triggers: curr_chk.int_triggers.clone(),
                        entry_measure: None,
                        saved_measures: Vec::new(),
                        node_id: p_nid,
                        pc: opt.target_pc,
                        detour_stack: p_ds,
                        entry_node: entry_nid,
                        entry_vars: curr_vars.clone(),
                        passives_fired: Vec::new(),
                    };
                    let outcomes = match self.advance_sym_dialogue_inner(frame, true) {
                        Ok(v) => v,
                        Err(e) => {
                            result = Err(e);
                            break 'entries;
                        }
                    };
                    for (end_frame, pause_opt) in outcomes {
                        if pause_opt.is_some() && end_frame.path_cond != FALSE {
                            let key = (end_frame.node_id, end_frame.pc, end_frame.detour_stack);
                            let prev = seen_pauses.get(&key).copied().unwrap_or(FALSE);
                            let not_prev = match self.mgr.not(prev) {
                                Ok(b) => b,
                                Err(e) => {
                                    result = Err(e);
                                    break 'entries;
                                }
                            };
                            let fresh = match self.mgr.and(end_frame.path_cond, not_prev) {
                                Ok(b) => b,
                                Err(e) => {
                                    result = Err(e);
                                    break 'entries;
                                }
                            };
                            if fresh != FALSE {
                                let merged = match self.mgr.or(prev, fresh) {
                                    Ok(b) => b,
                                    Err(e) => {
                                        result = Err(e);
                                        break 'entries;
                                    }
                                };
                                seen_pauses.insert(key, merged);
                                pending.push_back((key.0, key.1, key.2, fresh));
                            }
                        }
                    }
                }
            }
        }

        let ambient_err = self.error_bdd;
        self.error_bdd = orig_error;
        result?;
        self.mgr.and(reached, ambient_err)
    }

    fn mark_sym_visit(
        &mut self,
        frame: &mut SymDialogueFrame,
        node_id: u16,
    ) -> Result<(), SymbolicError> {
        if let Some(&tidx) = self.dlg.tracked_node_index.get(&node_id) {
            frame.visited_bits[tidx] = TRUE;
        }
        if let Some(&cidx) = self.dlg.counted_node_index.get(&node_id) {
            let cur = &frame.visit_counts[cidx];
            let one = sym_int_const(1);
            let sum = sym_int_add(&mut self.mgr, cur, &one)?;
            let cap = sym_int_const(255);
            let lt_cap = sym_int_lt(&mut self.mgr, &sum, &cap)?;
            frame.visit_counts[cidx] = sym_int_ite(&mut self.mgr, lt_cap, &sum, &cap)?;
        }
        Ok(())
    }

    /// Executes straight-line Yarn instructions symbolically from `start` until every active path
    /// either pauses at a `Choice` (`Some(pause_id)`), exits dialogue (`None`), or hits a runtime
    /// error (accumulated into `self.error_bdd`).
    fn advance_sym_dialogue(
        &mut self,
        start: SymDialogueFrame,
    ) -> Result<Vec<(SymDialogueFrame, Option<usize>)>, SymbolicError> {
        self.advance_sym_dialogue_inner(start, false)
    }

    fn advance_sym_dialogue_inner(
        &mut self,
        start: SymDialogueFrame,
        allow_ambient_pause: bool,
    ) -> Result<Vec<(SymDialogueFrame, Option<usize>)>, SymbolicError> {
        let mut results = Vec::new();
        let mut worklist: VecDeque<(SymDialogueFrame, usize)> = VecDeque::new();
        worklist.push_back((start, 0));

        while let Some((mut frame, steps)) = worklist.pop_front() {
            if frame.path_cond == FALSE {
                continue;
            }
            if steps >= MAX_DIALOGUE_STEPS_PER_TURN {
                self.error_bdd = self.mgr.or(self.error_bdd, frame.path_cond)?;
                continue;
            }
            let node_instrs_len = self.prog.nodes[frame.node_id as usize].instrs.len();
            if (frame.pc as usize) >= node_instrs_len {
                // Fell off end -> Return
                self.handle_sym_return(frame, steps + 1, &mut worklist, &mut results)?;
                continue;
            }

            let instr = self.prog.nodes[frame.node_id as usize].instrs[frame.pc as usize].clone();
            match instr {
                DialogueInstr::Choice { .. } => {
                    if allow_ambient_pause {
                        results.push((frame, Some(0)));
                    } else {
                        let pp = DialoguePausePoint {
                            node_id: frame.node_id,
                            pc: frame.pc,
                            detour_stack: frame.detour_stack,
                            entry_node: frame.entry_node,
                        };
                        let pid = *self.dlg.pause_index.get(&pp).ok_or_else(|| {
                            SymbolicError::Unsupported(format!(
                                "unexpected pause point {:?} not discovered statically",
                                pp
                            ))
                        })?;
                        results.push((frame, Some(pid)));
                    }
                }
                DialogueInstr::Line { interpolations, .. } => {
                    let mut err = FALSE;
                    {
                        let dctx = SymDialogueCtx {
                            visited_bits: frame.visited_bits.clone(),
                            visit_counts: frame.visit_counts.clone(),
                            active_node: frame.node_id,
                        };
                        for ie in &interpolations {
                            let _ = self.eval_expr_with_dlg(
                                ie,
                                &frame.vars,
                                None,
                                &frame.entry_vars,
                                &[],
                                &[],
                                frame.path_cond,
                                &mut err,
                                Some(&dctx),
                            )?;
                        }
                    }
                    if err != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                        let n_err = self.mgr.not(err)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                    }
                    if frame.path_cond != FALSE {
                        frame.pc += 1;
                        worklist.push_back((frame, steps + 1));
                    }
                }
                DialogueInstr::Set { var_id, op, expr } => {
                    let mut err = FALSE;
                    let rhs = {
                        let dctx = SymDialogueCtx {
                            visited_bits: frame.visited_bits.clone(),
                            visit_counts: frame.visit_counts.clone(),
                            active_node: frame.node_id,
                        };
                        self.eval_expr_with_dlg(
                            &expr,
                            &frame.vars,
                            None,
                            &frame.entry_vars,
                            &[],
                            &[],
                            frame.path_cond,
                            &mut err,
                            Some(&dctx),
                        )?
                    };
                    if err != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                        let n_err = self.mgr.not(err)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                    }
                    if frame.path_cond == FALSE {
                        continue;
                    }
                    let ty = self.prog.vars[var_id as usize].ty.clone();
                    let old_val = frame.vars[var_id as usize].clone();
                    let (next_val, in_bounds) =
                        self.combine_sym_assign(&ty, op, &old_val, &rhs)?;
                    if in_bounds != TRUE {
                        let n_ib = self.mgr.not(in_bounds)?;
                        let ovf = self.mgr.and(frame.path_cond, n_ib)?;
                        self.error_bdd = self.mgr.or(self.error_bdd, ovf)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, in_bounds)?;
                    }
                    if frame.path_cond == FALSE {
                        continue;
                    }
                    // Dialogue frame check (`node.modifies_mask`)
                    let allowed = self.prog.nodes[frame.node_id as usize]
                        .modifies_mask
                        .contains(var_id as u32);
                    if !allowed {
                        let same = sym_val_eq(&mut self.mgr, &old_val, &next_val)?;
                        let changed = self.mgr.not(same)?;
                        let ferr = self.mgr.and(frame.path_cond, changed)?;
                        if ferr != FALSE {
                            self.error_bdd = self.mgr.or(self.error_bdd, ferr)?;
                            frame.path_cond = self.mgr.and(frame.path_cond, same)?;
                        }
                    }
                    if frame.path_cond != FALSE {
                        frame.vars[var_id as usize] = next_val;
                        frame.pc += 1;
                        worklist.push_back((frame, steps + 1));
                    }
                }
                DialogueInstr::SetIndex {
                    var_id,
                    key,
                    op,
                    expr,
                } => {
                    let old_val = frame.vars[var_id as usize].clone();
                    let stmt = jaquay_ir::IrActionStmt::AssignIndex {
                        var_id,
                        key,
                        op,
                        expr,
                    };
                    let act_frame = SymFrame {
                        path_cond: frame.path_cond,
                        vars: frame.vars.clone(),
                        locals: Vec::new(),
                    };
                    let mut err = FALSE;
                    let out_frames =
                        self.exec_stmts(&[stmt], vec![act_frame], &frame.entry_vars, &mut err)?;
                    self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                    let allowed = self.prog.nodes[frame.node_id as usize]
                        .modifies_mask
                        .contains(var_id as u32);
                    for af in out_frames {
                        let mut cond = af.path_cond;
                        if !allowed {
                            let same =
                                sym_val_eq(&mut self.mgr, &old_val, &af.vars[var_id as usize])?;
                            let changed = self.mgr.not(same)?;
                            let ferr = self.mgr.and(cond, changed)?;
                            if ferr != FALSE {
                                self.error_bdd = self.mgr.or(self.error_bdd, ferr)?;
                                cond = self.mgr.and(cond, same)?;
                            }
                        }
                        if cond != FALSE {
                            let mut nf = frame.clone();
                            nf.path_cond = cond;
                            nf.vars = af.vars;
                            nf.pc += 1;
                            worklist.push_back((nf, steps + 1));
                        }
                    }
                }
                DialogueInstr::JumpIfFalse { cond, target_pc } => {
                    let mut err = FALSE;
                    let c = {
                        let dctx = SymDialogueCtx {
                            visited_bits: frame.visited_bits.clone(),
                            visit_counts: frame.visit_counts.clone(),
                            active_node: frame.node_id,
                        };
                        self.eval_bool_expr_with_dlg(
                            &cond,
                            &frame.vars,
                            None,
                            &frame.entry_vars,
                            &[],
                            &[],
                            frame.path_cond,
                            &mut err,
                            Some(&dctx),
                        )?
                    };
                    if err != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                        let n_err = self.mgr.not(err)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                    }
                    let then_cond = self.mgr.and(frame.path_cond, c)?;
                    let nc = self.mgr.not(c)?;
                    let else_cond = self.mgr.and(frame.path_cond, nc)?;
                    if then_cond != FALSE {
                        let mut tf = frame.clone();
                        tf.path_cond = then_cond;
                        tf.pc += 1;
                        worklist.push_back((tf, steps + 1));
                    }
                    if else_cond != FALSE {
                        let mut ef = frame;
                        ef.path_cond = else_cond;
                        ef.pc = target_pc;
                        worklist.push_back((ef, steps + 1));
                    }
                }
                DialogueInstr::Goto(target) => {
                    frame.pc = target;
                    worklist.push_back((frame, steps + 1));
                }
                DialogueInstr::NondetBranch { targets } => {
                    for (_, target_pc) in targets {
                        let mut nf = frame.clone();
                        nf.pc = target_pc;
                        worklist.push_back((nf, steps + 1));
                    }
                }
                DialogueInstr::InlineCheck {
                    check_id,
                    pass_pc,
                    fail_pc,
                } => {
                    let cid = check_id as usize;
                    let kind = self.prog.inline_checks[cid].kind.clone();
                    let slot_kind = self.dlg.check_lock_slots[cid].clone();

                    // Branch 1: Pass
                    let mut pf = frame.clone();
                    match &slot_kind {
                        CheckLockBddSlot::Passive => {}
                        CheckLockBddSlot::Red { .. } => {
                            pf.check_status[cid] = Some(sym_int_const(1));
                        }
                        CheckLockBddSlot::White {
                            wm_lo,
                            bool_trigger_bits,
                            int_trigger_slots,
                            ..
                        } => {
                            pf.check_status[cid] = Some(sym_int_const(1));
                            pf.check_wm[cid] = Some(sym_int_const(*wm_lo));
                            pf.check_bool_triggers[cid] = vec![FALSE; bool_trigger_bits.len()];
                            pf.check_int_triggers[cid] = int_trigger_slots
                                .iter()
                                .map(|&(_, tlo, _)| sym_int_const(tlo))
                                .collect();
                        }
                    }
                    pf.pc = pass_pc;
                    worklist.push_back((pf, steps + 1));

                    // Branch 2: Fail
                    let mut ff = frame;
                    match (kind, slot_kind) {
                        (IrInlineCheckKind::Passive, _) => {}
                        (IrInlineCheckKind::Red, _) => {
                            ff.check_status[cid] = Some(sym_int_const(2));
                        }
                        (
                            IrInlineCheckKind::White {
                                watermark,
                                reopen_triggers,
                            },
                            CheckLockBddSlot::White {
                                wm_lo,
                                wm_hi,
                                int_trigger_slots,
                                ..
                            },
                        ) => {
                            let mut err = FALSE;
                            let dctx = SymDialogueCtx {
                                visited_bits: ff.visited_bits.clone(),
                                visit_counts: ff.visit_counts.clone(),
                                active_node: ff.node_id,
                            };
                            let wm_val = self.eval_expr_with_dlg(
                                &watermark,
                                &ff.vars,
                                None,
                                &ff.entry_vars,
                                &[],
                                &[],
                                ff.path_cond,
                                &mut err,
                                Some(&dctx),
                            )?;
                            if err != FALSE {
                                self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                                let n_err = self.mgr.not(err)?;
                                ff.path_cond = self.mgr.and(ff.path_cond, n_err)?;
                            }
                            if ff.path_cond != FALSE {
                                match wm_val {
                                    SymVal::Int(wm_iv) => {
                                        let lo_c = sym_int_const(wm_lo);
                                        let hi_c = sym_int_const(wm_hi);
                                        let ge = sym_int_le(&mut self.mgr, &lo_c, &wm_iv)?;
                                        let le = sym_int_le(&mut self.mgr, &wm_iv, &hi_c)?;
                                        let in_b = self.mgr.and(ge, le)?;
                                        if in_b != TRUE {
                                            let n_ib = self.mgr.not(in_b)?;
                                            let ovf = self.mgr.and(ff.path_cond, n_ib)?;
                                            self.error_bdd = self.mgr.or(self.error_bdd, ovf)?;
                                            ff.path_cond = self.mgr.and(ff.path_cond, in_b)?;
                                        }
                                        ff.check_status[cid] = Some(sym_int_const(2));
                                        ff.check_wm[cid] = Some(wm_iv);
                                    }
                                    _ => {
                                        self.error_bdd =
                                            self.mgr.or(self.error_bdd, ff.path_cond)?;
                                        ff.path_cond = FALSE;
                                    }
                                }
                            }
                            if ff.path_cond != FALSE && !reopen_triggers.is_empty() {
                                let mut b_snaps = Vec::new();
                                let mut i_snaps = Vec::new();
                                let mut i_idx = 0usize;
                                for tr in &reopen_triggers {
                                    if ff.path_cond == FALSE {
                                        break;
                                    }
                                    match tr {
                                        IrReopenTrigger::Bool(expr) => {
                                            let mut terr = FALSE;
                                            let b_val = self.eval_bool_expr_with_dlg(
                                                expr,
                                                &ff.vars,
                                                None,
                                                &ff.entry_vars,
                                                &[],
                                                &[],
                                                ff.path_cond,
                                                &mut terr,
                                                Some(&dctx),
                                            )?;
                                            if terr != FALSE {
                                                self.error_bdd =
                                                    self.mgr.or(self.error_bdd, terr)?;
                                                let n_err = self.mgr.not(terr)?;
                                                ff.path_cond = self.mgr.and(ff.path_cond, n_err)?;
                                            }
                                            b_snaps.push(b_val);
                                        }
                                        IrReopenTrigger::Int(expr) => {
                                            let (_, tlo, thi) = int_trigger_slots[i_idx];
                                            let mut terr = FALSE;
                                            let iv_val = self.eval_expr_with_dlg(
                                                expr,
                                                &ff.vars,
                                                None,
                                                &ff.entry_vars,
                                                &[],
                                                &[],
                                                ff.path_cond,
                                                &mut terr,
                                                Some(&dctx),
                                            )?;
                                            if terr != FALSE {
                                                self.error_bdd =
                                                    self.mgr.or(self.error_bdd, terr)?;
                                                let n_err = self.mgr.not(terr)?;
                                                ff.path_cond = self.mgr.and(ff.path_cond, n_err)?;
                                            }
                                            if ff.path_cond != FALSE {
                                                match iv_val {
                                                    SymVal::Int(iv) => {
                                                        let lo_c = sym_int_const(tlo);
                                                        let hi_c = sym_int_const(thi);
                                                        let ge = sym_int_le(&mut self.mgr, &lo_c, &iv)?;
                                                        let le = sym_int_le(&mut self.mgr, &iv, &hi_c)?;
                                                        let in_b = self.mgr.and(ge, le)?;
                                                        if in_b != TRUE {
                                                            let n_ib = self.mgr.not(in_b)?;
                                                            let ovf = self.mgr.and(ff.path_cond, n_ib)?;
                                                            self.error_bdd =
                                                                self.mgr.or(self.error_bdd, ovf)?;
                                                            ff.path_cond =
                                                                self.mgr.and(ff.path_cond, in_b)?;
                                                        }
                                                        i_snaps.push(iv);
                                                    }
                                                    _ => {
                                                        self.error_bdd = self
                                                            .mgr
                                                            .or(self.error_bdd, ff.path_cond)?;
                                                        ff.path_cond = FALSE;
                                                    }
                                                }
                                            }
                                            i_idx += 1;
                                        }
                                    }
                                }
                                if ff.path_cond != FALSE {
                                    ff.check_bool_triggers[cid] = b_snaps;
                                    ff.check_int_triggers[cid] = i_snaps;
                                }
                            }
                        }
                        _ => unreachable!(),
                    }
                    if ff.path_cond != FALSE {
                        ff.pc = fail_pc;
                        worklist.push_back((ff, steps + 1));
                    }
                }
                DialogueInstr::JumpNode(target_node) => {
                    let next_measure = self.eval_sym_loop_edge_measure(&mut frame, target_node)?;
                    if frame.path_cond == FALSE {
                        continue;
                    }
                    self.mark_sym_visit(&mut frame, target_node)?;
                    frame.node_id = target_node;
                    frame.pc = 0;
                    frame.entry_measure = next_measure;
                    worklist.push_back((frame, steps + 1));
                }
                DialogueInstr::DetourNode {
                    target_node,
                    return_pc,
                } => {
                    if !v1::detour_can_push(frame.detour_stack) {
                        self.error_bdd = self.mgr.or(self.error_bdd, frame.path_cond)?;
                        continue;
                    }
                    let next_measure = self.eval_sym_loop_edge_measure(&mut frame, target_node)?;
                    if frame.path_cond == FALSE {
                        continue;
                    }
                    let ret_addr = jaquay_kernel::encode_ret_addr(frame.node_id, return_pc)
                        .expect("compiled node_id/pc fit in 15-bit return address");
                    frame.detour_stack = v1::detour_push_packed(frame.detour_stack, ret_addr);
                    frame.saved_measures.push(frame.entry_measure.take());
                    self.mark_sym_visit(&mut frame, target_node)?;
                    frame.node_id = target_node;
                    frame.pc = 0;
                    frame.entry_measure = next_measure;
                    worklist.push_back((frame, steps + 1));
                }
                DialogueInstr::Return => {
                    self.handle_sym_return(frame, steps + 1, &mut worklist, &mut results)?;
                }
                DialogueInstr::Stop => {
                    self.handle_sym_exit(frame, &mut results)?;
                }
                DialogueInstr::DoAction(aid) => {
                    let body = self.prog.actions[aid as usize].body.clone();
                    let af = SymFrame {
                        path_cond: frame.path_cond,
                        vars: frame.vars.clone(),
                        locals: Vec::new(),
                    };
                    let mut err = FALSE;
                    let outs = self.exec_stmts(&body, vec![af], &frame.vars, &mut err)?;
                    self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                    for o in outs {
                        if o.path_cond != FALSE {
                            let mut nf = frame.clone();
                            nf.path_cond = o.path_cond;
                            nf.vars = o.vars;
                            nf.pc += 1;
                            worklist.push_back((nf, steps + 1));
                        }
                    }
                }
                DialogueInstr::DoActionWith { action_id, args } => {
                    // Enumerate concrete parameter combinations matching symbolic arg expressions.
                    let act = &self.prog.actions[action_id as usize];
                    let body = act.body.clone();
                    let tuples = enumerate_action_arg_tuples(self.prog, action_id)?;
                    let mut arg_syms = Vec::with_capacity(args.len());
                    let mut err = FALSE;
                    {
                        let dctx = SymDialogueCtx {
                            visited_bits: frame.visited_bits.clone(),
                            visit_counts: frame.visit_counts.clone(),
                            active_node: frame.node_id,
                        };
                        for a in &args {
                            arg_syms.push(self.eval_expr_with_dlg(
                                a,
                                &frame.vars,
                                None,
                                &frame.entry_vars,
                                &[],
                                &[],
                                frame.path_cond,
                                &mut err,
                                Some(&dctx),
                            )?);
                        }
                    }
                    if err != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                        let n_err = self.mgr.not(err)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                    }
                    let mut any_matched = FALSE;
                    for tuple in tuples {
                        let mut m = frame.path_cond;
                        for (asym, &cval) in arg_syms.iter().zip(tuple.iter()) {
                            let csym = self.const_to_sym(cval);
                            let eq = sym_val_eq(&mut self.mgr, asym, &csym)?;
                            m = self.mgr.and(m, eq)?;
                        }
                        if m == FALSE {
                            continue;
                        }
                        any_matched = self.mgr.or(any_matched, m)?;
                        let af = SymFrame {
                            path_cond: m,
                            vars: frame.vars.clone(),
                            locals: tuple,
                        };
                        let mut aerr = FALSE;
                        let outs = self.exec_stmts(&body, vec![af], &frame.vars, &mut aerr)?;
                        self.error_bdd = self.mgr.or(self.error_bdd, aerr)?;
                        for o in outs {
                            if o.path_cond != FALSE {
                                let mut nf = frame.clone();
                                nf.path_cond = o.path_cond;
                                nf.vars = o.vars;
                                nf.pc += 1;
                                worklist.push_back((nf, steps + 1));
                            }
                        }
                    }
                    // Any path where argument fell outside parameter domain -> BoundsOverflow error!
                    let n_matched = self.mgr.not(any_matched)?;
                    let oob = self.mgr.and(frame.path_cond, n_matched)?;
                    if oob != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, oob)?;
                    }
                }
                DialogueInstr::Assume(expr) => {
                    let mut err = FALSE;
                    let ok = {
                        let dctx = SymDialogueCtx {
                            visited_bits: frame.visited_bits.clone(),
                            visit_counts: frame.visit_counts.clone(),
                            active_node: frame.node_id,
                        };
                        self.eval_bool_expr_with_dlg(
                            &expr,
                            &frame.vars,
                            None,
                            &frame.entry_vars,
                            &[],
                            &[],
                            frame.path_cond,
                            &mut err,
                            Some(&dctx),
                        )?
                    };
                    if err != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                        let n_err = self.mgr.not(err)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                    }
                    frame.path_cond = self.mgr.and(frame.path_cond, ok)?;
                    if frame.path_cond != FALSE {
                        frame.pc += 1;
                        worklist.push_back((frame, steps + 1));
                    }
                }
                DialogueInstr::Emit { args, .. } => {
                    let mut err = FALSE;
                    if args
                        .iter()
                        .any(|a| matches!(a, jaquay_ir::IrEmitArg::Expr { .. }))
                    {
                        let dctx = SymDialogueCtx {
                            visited_bits: frame.visited_bits.clone(),
                            visit_counts: frame.visit_counts.clone(),
                            active_node: frame.node_id,
                        };
                        for a in &args {
                            if let jaquay_ir::IrEmitArg::Expr { expr, .. } = a {
                                let _ = self.eval_expr_with_dlg(
                                    expr,
                                    &frame.vars,
                                    None,
                                    &frame.entry_vars,
                                    &[],
                                    &[],
                                    frame.path_cond,
                                    &mut err,
                                    Some(&dctx),
                                )?;
                            }
                        }
                    }
                    if err != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                        let n_err = self.mgr.not(err)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                    }
                    if frame.path_cond != FALSE {
                        frame.pc += 1;
                        worklist.push_back((frame, steps + 1));
                    }
                }
                DialogueInstr::RecordMatchArm { table_id, arm_idx } => {
                    let slot = &mut self.match_arm_guards[table_id as usize][arm_idx as usize];
                    *slot = self.mgr.or(*slot, frame.path_cond)?;
                    frame.pc += 1;
                    worklist.push_back((frame, steps + 1));
                }
                DialogueInstr::RecordInterjection { interjection_id } => {
                    let slot = &mut self.interjection_guards[interjection_id as usize];
                    *slot = self.mgr.or(*slot, frame.path_cond)?;
                    frame.pc += 1;
                    worklist.push_back((frame, steps + 1));
                }
                DialogueInstr::RecordPassiveCheck { passive_id } => {
                    let slot = &mut self.passive_guards[passive_id as usize];
                    *slot = self.mgr.or(*slot, frame.path_cond)?;
                    if allow_ambient_pause {
                        let aslot = &mut self.ambient_passive_guards[passive_id as usize];
                        *aslot = self.mgr.or(*aslot, frame.path_cond)?;
                    } else if !frame.passives_fired.contains(&passive_id) {
                        frame.passives_fired.push(passive_id);
                    }
                    frame.pc += 1;
                    worklist.push_back((frame, steps + 1));
                }
                DialogueInstr::GuardOnce { once_bit, skip_pc } => {
                    let idx = once_bit as usize;
                    let already = frame.once_bits[idx];
                    let skip_cond = self.mgr.and(frame.path_cond, already)?;
                    if skip_cond != FALSE {
                        let mut skipped = frame.clone();
                        skipped.path_cond = skip_cond;
                        skipped.pc = skip_pc;
                        worklist.push_back((skipped, steps + 1));
                    }
                    let not_already = self.mgr.not(already)?;
                    let take_cond = self.mgr.and(frame.path_cond, not_already)?;
                    if take_cond != FALSE {
                        frame.path_cond = take_cond;
                        frame.once_bits[idx] = TRUE;
                        frame.pc += 1;
                        worklist.push_back((frame, steps + 1));
                    }
                }
                DialogueInstr::UncoveredMatch { .. } => {
                    self.error_bdd = self.mgr.or(self.error_bdd, frame.path_cond)?;
                }
                DialogueInstr::Assert(expr) => {
                    let mut err = FALSE;
                    let ok = {
                        let dctx = SymDialogueCtx {
                            visited_bits: frame.visited_bits.clone(),
                            visit_counts: frame.visit_counts.clone(),
                            active_node: frame.node_id,
                        };
                        self.eval_bool_expr_with_dlg(
                            &expr,
                            &frame.vars,
                            None,
                            &frame.entry_vars,
                            &[],
                            &[],
                            frame.path_cond,
                            &mut err,
                            Some(&dctx),
                        )?
                    };
                    if err != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                        let n_err = self.mgr.not(err)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
                    }
                    let n_ok = self.mgr.not(ok)?;
                    let failed = self.mgr.and(frame.path_cond, n_ok)?;
                    if failed != FALSE {
                        self.error_bdd = self.mgr.or(self.error_bdd, failed)?;
                        frame.path_cond = self.mgr.and(frame.path_cond, ok)?;
                    }
                    if frame.path_cond != FALSE {
                        frame.pc += 1;
                        worklist.push_back((frame, steps + 1));
                    }
                }
            }
        }

        Ok(results)
    }

    fn handle_sym_return(
        &mut self,
        mut frame: SymDialogueFrame,
        next_steps: usize,
        worklist: &mut VecDeque<(SymDialogueFrame, usize)>,
        results: &mut Vec<(SymDialogueFrame, Option<usize>)>,
    ) -> Result<(), SymbolicError> {
        if v1::detour_depth(frame.detour_stack) > 0 {
            let ret_addr = v1::detour_top_packed(frame.detour_stack);
            frame.detour_stack = v1::detour_pop_packed(frame.detour_stack);
            let (ret_node, ret_pc) = jaquay_kernel::decode_ret_addr(ret_addr);
            frame.node_id = ret_node;
            frame.pc = ret_pc;
            frame.entry_measure = frame.saved_measures.pop().flatten();
            worklist.push_back((frame, next_steps));
            Ok(())
        } else {
            self.handle_sym_exit(frame, results)
        }
    }

    fn handle_sym_exit(
        &mut self,
        mut frame: SymDialogueFrame,
        results: &mut Vec<(SymDialogueFrame, Option<usize>)>,
    ) -> Result<(), SymbolicError> {
        if let Some(ens) = self.prog.nodes[frame.entry_node as usize].ensures.clone() {
            let mut err = FALSE;
            // On exit, `dialogue` is already `None` in `jaquay-ir::exit_dialogue_and_check_ensures`.
            let ens_ok = self.eval_bool_expr(
                &ens,
                &frame.vars,
                Some(&frame.vars),
                &frame.entry_vars,
                &[],
                &[],
                frame.path_cond,
                &mut err,
            )?;
            if err != FALSE {
                self.error_bdd = self.mgr.or(self.error_bdd, err)?;
                let n_err = self.mgr.not(err)?;
                frame.path_cond = self.mgr.and(frame.path_cond, n_err)?;
            }
            let n_ok = self.mgr.not(ens_ok)?;
            let fail_ens = self.mgr.and(frame.path_cond, n_ok)?;
            if fail_ens != FALSE {
                self.error_bdd = self.mgr.or(self.error_bdd, fail_ens)?;
                frame.path_cond = self.mgr.and(frame.path_cond, ens_ok)?;
            }
        }
        if frame.path_cond != FALSE {
            results.push((frame, None));
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_dialogue_partition(
        &mut self,
        curr_vars: &[SymVal],
        curr_visited: &[Bdd],
        curr_once: &[Bdd],
        curr_vc: &[SymInt],
        curr_chk: &CheckLockSyms,
        curr_measure: Option<&SymInt>,
        curr_saved_measures: &[SymInt],
        was_in_dialogue: bool,
        end: &SymDialogueFrame,
        next_pause_id: Option<usize>,
    ) -> Result<(), SymbolicError> {
        if end.path_cond == FALSE {
            return Ok(());
        }
        let mut rel = end.path_cond;
        let mut mod_vars = Vec::new();
        let mut extra_mod_bits = Vec::new();

        // 1. State variables
        for (vid, (curr_v, end_v)) in curr_vars
            .iter()
            .zip(end.vars.iter())
            .enumerate()
            .take(self.prog.vars.len())
        {
            let unchanged = sym_val_eq(&mut self.mgr, curr_v, end_v)?;
            if unchanged == TRUE {
                continue;
            }
            mod_vars.push(vid as u16);
            let slot = self.slots[vid].clone();
            let eq_next = self.encode_slot_next_eq(&slot, end_v)?;
            rel = self.mgr.and(rel, eq_next)?;
        }

        // 2. Dialogue pause-point slot
        if self.dlg.has_pause_points() {
            let next_pid = next_pause_id.unwrap_or(0);
            let eq_dlg = self.encode_dialogue_id_eq(next_pid, true)?;
            rel = self.mgr.and(rel, eq_dlg)?;
            extra_mod_bits.extend_from_slice(&self.dlg.dialogue_bits);
        }

        // 3. Visited bits
        for (idx, &bit) in self.dlg.visited_bits.iter().enumerate() {
            let nv_expr = end.visited_bits[idx];
            if nv_expr == curr_visited[idx] {
                continue;
            }
            let nv = self.mgr.var(2 * bit + 1)?;
            let eq = self.mgr.iff(nv, nv_expr)?;
            rel = self.mgr.and(rel, eq)?;
            extra_mod_bits.push(bit);
        }

        // 4. Once-choice bits
        for (idx, &bit) in self.dlg.once_bits.iter().enumerate() {
            let nv_expr = end.once_bits[idx];
            if nv_expr == curr_once[idx] {
                continue;
            }
            let nv = self.mgr.var(2 * bit + 1)?;
            let eq = self.mgr.iff(nv, nv_expr)?;
            rel = self.mgr.and(rel, eq)?;
            extra_mod_bits.push(bit);
        }

        // 5. Visit count slots
        for (idx, slot) in self.dlg.visit_count_slots.clone().iter().enumerate() {
            let unchanged = sym_int_eq(&mut self.mgr, &curr_vc[idx], &end.visit_counts[idx])?;
            if unchanged == TRUE {
                continue;
            }
            let eq = self.encode_slot_next_eq(slot, &SymVal::Int(end.visit_counts[idx].clone()))?;
            rel = self.mgr.and(rel, eq)?;
            slot.collect_bits(&mut extra_mod_bits);
        }

        // 6. Entry-var shadow slots for `old(var)` across Choice pauses:
        //    - Entering a pause (`!was_in_dialogue && next_pause_id.is_some()`): save `curr_vars[vid]`.
        //    - Exiting from a pause (`was_in_dialogue && next_pause_id.is_none()`): reset to `init`.
        //    - Pausing -> pausing (`was_in_dialogue && next_pause_id.is_some()`): unchanged (keep saved!).
        //    - Single-turn enter -> exit (`!was_in_dialogue && next_pause_id.is_none()`): unchanged (stays init!).
        if !self.dlg.entry_vars.is_empty() {
            let ev_ids = self.dlg.entry_vars.clone();
            let ev_slots = self.dlg.entry_var_slots.clone();
            if !was_in_dialogue && next_pause_id.is_some() {
                for (&vid, slot) in ev_ids.iter().zip(ev_slots.iter()) {
                    let eq = self.encode_slot_next_eq(slot, &curr_vars[vid as usize])?;
                    rel = self.mgr.and(rel, eq)?;
                    slot.collect_bits(&mut extra_mod_bits);
                }
            } else if was_in_dialogue && next_pause_id.is_none() {
                for (&vid, slot) in ev_ids.iter().zip(ev_slots.iter()) {
                    let eq = self.encode_slot_next_const(slot, self.prog.vars[vid as usize].init)?;
                    rel = self.mgr.and(rel, eq)?;
                    slot.collect_bits(&mut extra_mod_bits);
                }
            }
        }

        // 7. Inline White/Red check lock slots
        let chk_slots = self.dlg.check_lock_slots.clone();
        for (cid, cs) in chk_slots.iter().enumerate() {
            match cs {
                CheckLockBddSlot::Passive => {}
                CheckLockBddSlot::Red { status_slot } => {
                    let c_st = curr_chk.statuses[cid].as_ref().unwrap();
                    let e_st = end.check_status[cid].as_ref().unwrap();
                    if sym_int_eq(&mut self.mgr, c_st, e_st)? != TRUE {
                        let eq = self.encode_slot_next_eq(status_slot, &SymVal::Int(e_st.clone()))?;
                        rel = self.mgr.and(rel, eq)?;
                        status_slot.collect_bits(&mut extra_mod_bits);
                    }
                }
                CheckLockBddSlot::White {
                    status_slot,
                    wm_slot,
                    bool_trigger_bits,
                    int_trigger_slots,
                    ..
                } => {
                    let c_st = curr_chk.statuses[cid].as_ref().unwrap();
                    let e_st = end.check_status[cid].as_ref().unwrap();
                    if sym_int_eq(&mut self.mgr, c_st, e_st)? != TRUE {
                        let eq = self.encode_slot_next_eq(status_slot, &SymVal::Int(e_st.clone()))?;
                        rel = self.mgr.and(rel, eq)?;
                        status_slot.collect_bits(&mut extra_mod_bits);
                    }
                    let c_wm = curr_chk.wms[cid].as_ref().unwrap();
                    let e_wm = end.check_wm[cid].as_ref().unwrap();
                    if sym_int_eq(&mut self.mgr, c_wm, e_wm)? != TRUE {
                        let eq = self.encode_slot_next_eq(wm_slot, &SymVal::Int(e_wm.clone()))?;
                        rel = self.mgr.and(rel, eq)?;
                        wm_slot.collect_bits(&mut extra_mod_bits);
                    }
                    for (bi, &bit) in bool_trigger_bits.iter().enumerate() {
                        let c_b = curr_chk.bool_triggers[cid][bi];
                        let e_b = end.check_bool_triggers[cid][bi];
                        if c_b != e_b {
                            let next_v = self.mgr.var(2 * bit + 1)?;
                            let eq = self.mgr.iff(next_v, e_b)?;
                            rel = self.mgr.and(rel, eq)?;
                            extra_mod_bits.push(bit);
                        }
                    }
                    for (ii, (tslot, _, _)) in int_trigger_slots.iter().enumerate() {
                        let c_i = &curr_chk.int_triggers[cid][ii];
                        let e_i = &end.check_int_triggers[cid][ii];
                        if sym_int_eq(&mut self.mgr, c_i, e_i)? != TRUE {
                            let eq = self.encode_slot_next_eq(tslot, &SymVal::Int(e_i.clone()))?;
                            rel = self.mgr.and(rel, eq)?;
                            tslot.collect_bits(&mut extra_mod_bits);
                        }
                    }
                }
            }
        }

        // 8. `decreases:` entry_measure and saved_measures shadow slots across Choice pauses
        if let Some((slot, mlo, _)) = self.dlg.measure_slot.clone() {
            let next_m = match next_pause_id {
                Some(_) if end.entry_measure.is_some() => end.entry_measure.clone().unwrap(),
                _ => sym_int_const(mlo),
            };
            let cur_m = curr_measure.unwrap();
            if sym_int_eq(&mut self.mgr, cur_m, &next_m)? != TRUE {
                let eq = self.encode_slot_next_eq(&slot, &SymVal::Int(next_m))?;
                rel = self.mgr.and(rel, eq)?;
                slot.collect_bits(&mut extra_mod_bits);
            }
        }
        let saved_slots = self.dlg.saved_measure_slots.clone();
        for (d, (slot, mlo, _)) in saved_slots.iter().enumerate() {
            let next_sm = match next_pause_id {
                Some(_) => end
                    .saved_measures
                    .get(d)
                    .and_then(|m| m.clone())
                    .unwrap_or_else(|| sym_int_const(*mlo)),
                None => sym_int_const(*mlo),
            };
            if sym_int_eq(&mut self.mgr, &curr_saved_measures[d], &next_sm)? != TRUE {
                let eq = self.encode_slot_next_eq(slot, &SymVal::Int(next_sm))?;
                rel = self.mgr.and(rel, eq)?;
                slot.collect_bits(&mut extra_mod_bits);
            }
        }

        if rel != FALSE {
            let part_idx = self.partitions.len();
            self.push_partition_with_bits(rel, &mod_vars, &extra_mod_bits)?;
            for &pid in &end.passives_fired {
                self.passive_trans[pid as usize].push(part_idx);
            }
        }
        Ok(())
    }
}
