//! Dialogue bit-vector state encoding, valid-domain constraints, and concrete state decoding.

use super::bv::*;
use super::layout::*;
use super::model::*;
use super::{Bdd, FALSE, SymbolicError, TRUE};
use jaquay_ir::{BitSet256, CheckLockState, Value, WorldState};

impl<'a> SymbolicModel<'a> {
    /// Returns the BDD for `dialogue == None` (`dialogue_slot == 0`), or `TRUE` if no pause points.
    pub(crate) fn not_in_dialogue_bdd(&mut self) -> Result<Bdd, SymbolicError> {
        if !self.dlg.has_pause_points() {
            return Ok(TRUE);
        }
        self.encode_dialogue_id_eq(0, false)
    }

    /// Returns the BDD for `dialogue != None` (`dialogue_slot != 0`), or `FALSE` if no pause points.
    pub(in crate::bdd) fn in_dialogue_bdd(&mut self) -> Result<Bdd, SymbolicError> {
        if !self.dlg.has_pause_points() {
            return Ok(FALSE);
        }
        let not_in = self.not_in_dialogue_bdd()?;
        self.mgr.not(not_in)
    }

    /// Encodes `dialogue_slot == id` on current (`next == false`) or next (`next == true`) bits.
    pub(in crate::bdd) fn encode_dialogue_id_eq(
        &mut self,
        id: usize,
        next: bool,
    ) -> Result<Bdd, SymbolicError> {
        let bits = self.dlg.dialogue_bits.clone();
        let mut acc = TRUE;
        for (i, &b) in bits.iter().enumerate() {
            let v = if next { 2 * b + 1 } else { 2 * b };
            let lit = if ((id >> i) & 1) != 0 {
                self.mgr.var(v)?
            } else {
                self.mgr.nvar(v)?
            };
            acc = self.mgr.and(acc, lit)?;
        }
        Ok(acc)
    }

    /// Returns the BDD for `at_node(nid)` in the current state.
    pub(in crate::bdd) fn at_node_curr_bdd(&mut self, nid: u16) -> Result<Bdd, SymbolicError> {
        if !self.dlg.has_pause_points() {
            return Ok(FALSE);
        }
        let matching_ids: Vec<usize> = self
            .dlg
            .pause_points
            .iter()
            .enumerate()
            .filter(|(_, pp)| pp.node_id == nid)
            .map(|(i, _)| i + 1)
            .collect();
        let mut acc = FALSE;
        for pid in matching_ids {
            let eq = self.encode_dialogue_id_eq(pid, false)?;
            acc = self.mgr.or(acc, eq)?;
        }
        Ok(acc)
    }

    pub(in crate::bdd) fn curr_visited_bdds(&mut self) -> Result<Vec<Bdd>, SymbolicError> {
        let bits = self.dlg.visited_bits.clone();
        bits.iter().map(|&b| self.mgr.var(2 * b)).collect()
    }

    pub(in crate::bdd) fn curr_once_bdds(&mut self) -> Result<Vec<Bdd>, SymbolicError> {
        let bits = self.dlg.once_bits.clone();
        bits.iter().map(|&b| self.mgr.var(2 * b)).collect()
    }

    pub(in crate::bdd) fn curr_visit_count_syms(&mut self) -> Result<Vec<SymInt>, SymbolicError> {
        let slots = self.dlg.visit_count_slots.clone();
        let mut out = Vec::with_capacity(slots.len());
        for s in &slots {
            match self.slot_to_curr_sym(s)? {
                SymVal::Int(iv) => out.push(iv),
                _ => unreachable!("visit count slot is always IntRange"),
            }
        }
        Ok(out)
    }

    pub(in crate::bdd) fn curr_check_lock_syms(&mut self) -> Result<CheckLockSyms, SymbolicError> {
        let slots = self.dlg.check_lock_slots.clone();
        let mut statuses = Vec::with_capacity(slots.len());
        let mut wms = Vec::with_capacity(slots.len());
        let mut bool_triggers = Vec::with_capacity(slots.len());
        let mut int_triggers = Vec::with_capacity(slots.len());
        for s in &slots {
            match s {
                CheckLockBddSlot::Passive => {
                    statuses.push(None);
                    wms.push(None);
                    bool_triggers.push(Vec::new());
                    int_triggers.push(Vec::new());
                }
                CheckLockBddSlot::Red { status_slot } => {
                    let st = match self.slot_to_curr_sym(status_slot)? {
                        SymVal::Int(iv) => iv,
                        _ => unreachable!(),
                    };
                    statuses.push(Some(st));
                    wms.push(None);
                    bool_triggers.push(Vec::new());
                    int_triggers.push(Vec::new());
                }
                CheckLockBddSlot::White {
                    status_slot,
                    wm_slot,
                    bool_trigger_bits,
                    int_trigger_slots,
                    ..
                } => {
                    let st = match self.slot_to_curr_sym(status_slot)? {
                        SymVal::Int(iv) => iv,
                        _ => unreachable!(),
                    };
                    let wm = match self.slot_to_curr_sym(wm_slot)? {
                        SymVal::Int(iv) => iv,
                        _ => unreachable!(),
                    };
                    let mut bts = Vec::with_capacity(bool_trigger_bits.len());
                    for &bit in bool_trigger_bits {
                        bts.push(self.mgr.var(2 * bit)?);
                    }
                    let mut its = Vec::with_capacity(int_trigger_slots.len());
                    for (tslot, _, _) in int_trigger_slots {
                        match self.slot_to_curr_sym(tslot)? {
                            SymVal::Int(iv) => its.push(iv),
                            _ => unreachable!(),
                        }
                    }
                    statuses.push(Some(st));
                    wms.push(Some(wm));
                    bool_triggers.push(bts);
                    int_triggers.push(its);
                }
            }
        }
        Ok(CheckLockSyms {
            statuses,
            wms,
            bool_triggers,
            int_triggers,
        })
    }

    pub(in crate::bdd) fn curr_measure_syms(
        &mut self,
    ) -> Result<(Option<SymInt>, Vec<SymInt>), SymbolicError> {
        let cur_m = match self.dlg.measure_slot.clone() {
            Some((slot, _, _)) => match self.slot_to_curr_sym(&slot)? {
                SymVal::Int(iv) => Some(iv),
                _ => unreachable!(),
            },
            None => None,
        };
        let saved_slots = self.dlg.saved_measure_slots.clone();
        let mut saved = Vec::with_capacity(saved_slots.len());
        for (slot, _, _) in &saved_slots {
            match self.slot_to_curr_sym(slot)? {
                SymVal::Int(iv) => saved.push(iv),
                _ => unreachable!(),
            }
        }
        Ok((cur_m, saved))
    }

    /// Appends `valid_domain` constraints for dialogue pause slot, visit counts, check lock slots,
    /// `decreases:` measure slots, and canonical `entry_var_slots`.
    pub(in crate::bdd) fn dialogue_valid_domain(&mut self) -> Result<Bdd, SymbolicError> {
        let mut acc = TRUE;
        if self.dlg.has_pause_points() {
            let bits = self.dlg.dialogue_bits.clone();
            let curr = self.curr_bit_bdds(&bits)?;
            let le = sym_unsigned_le_const(&mut self.mgr, &curr, self.dlg.pause_points.len() as u64)?;
            acc = self.mgr.and(acc, le)?;
        }
        let vc_slots = self.dlg.visit_count_slots.clone();
        for s in &vc_slots {
            let sv = self.slot_valid_curr(s)?;
            acc = self.mgr.and(acc, sv)?;
        }
        let ev_slots = self.dlg.entry_var_slots.clone();
        let ev_ids = self.dlg.entry_vars.clone();
        if !ev_slots.is_empty() {
            let not_in_dlg = self.not_in_dialogue_bdd()?;
            for (vid, slot) in ev_ids.iter().zip(ev_slots.iter()) {
                let sv = self.slot_valid_curr(slot)?;
                acc = self.mgr.and(acc, sv)?;
                let init_eq =
                    self.encode_slot_const(slot, self.prog.vars[*vid as usize].init, false)?;
                let pinned = self.mgr.implies(not_in_dlg, init_eq)?;
                acc = self.mgr.and(acc, pinned)?;
            }
        }
        // Check lock slots (`Red`: 0..=2; `White`: 0..=2 + wm pinned to `wm_lo` when status != 2).
        let chk_slots = self.dlg.check_lock_slots.clone();
        for cs in &chk_slots {
            match cs {
                CheckLockBddSlot::Passive => {}
                CheckLockBddSlot::Red { status_slot } => {
                    let sv = self.slot_valid_curr(status_slot)?;
                    acc = self.mgr.and(acc, sv)?;
                }
                CheckLockBddSlot::White {
                    status_slot,
                    wm_slot,
                    wm_lo,
                    bool_trigger_bits,
                    int_trigger_slots,
                    ..
                } => {
                    let sv = self.slot_valid_curr(status_slot)?;
                    let wv = self.slot_valid_curr(wm_slot)?;
                    acc = self.mgr.and(acc, sv)?;
                    acc = self.mgr.and(acc, wv)?;
                    let is_locked = self.encode_slot_const(status_slot, Value::Int(2), false)?;
                    let not_locked = self.mgr.not(is_locked)?;
                    let wm_pinned = self.encode_slot_const(wm_slot, Value::Int(*wm_lo), false)?;
                    let imp = self.mgr.implies(not_locked, wm_pinned)?;
                    acc = self.mgr.and(acc, imp)?;
                    for &bit in bool_trigger_bits {
                        let b_zero = self.mgr.nvar(2 * bit)?;
                        let b_imp = self.mgr.implies(not_locked, b_zero)?;
                        acc = self.mgr.and(acc, b_imp)?;
                    }
                    for (tslot, tlo, _) in int_trigger_slots {
                        let tv = self.slot_valid_curr(tslot)?;
                        acc = self.mgr.and(acc, tv)?;
                        let t_pin = self.encode_slot_const(tslot, Value::Int(*tlo), false)?;
                        let t_imp = self.mgr.implies(not_locked, t_pin)?;
                        acc = self.mgr.and(acc, t_imp)?;
                    }
                }
            }
        }
        // `decreases:` measure register pinned to `mlo` whenever not paused in a measured node.
        if let Some((slot, mlo, _)) = self.dlg.measure_slot.clone() {
            let sv = self.slot_valid_curr(&slot)?;
            acc = self.mgr.and(acc, sv)?;
            let mut active = FALSE;
            let pps = self.dlg.pause_points.clone();
            for (idx, pp) in pps.iter().enumerate() {
                if self.prog.nodes[pp.node_id as usize].decreases.is_some() {
                    let eq = self.encode_dialogue_id_eq(idx + 1, false)?;
                    active = self.mgr.or(active, eq)?;
                }
            }
            let inactive = self.mgr.not(active)?;
            let pinned = self.encode_slot_const(&slot, Value::Int(mlo), false)?;
            let imp = self.mgr.implies(inactive, pinned)?;
            acc = self.mgr.and(acc, imp)?;
        }
        let saved_slots = self.dlg.saved_measure_slots.clone();
        if !saved_slots.is_empty() {
            let pps = self.dlg.pause_points.clone();
            for (d, (slot, mlo, _)) in saved_slots.iter().enumerate() {
                let sv = self.slot_valid_curr(slot)?;
                acc = self.mgr.and(acc, sv)?;
                let mut active = FALSE;
                for (idx, pp) in pps.iter().enumerate() {
                    let callers = detour_stack_caller_nodes(pp.detour_stack);
                    if callers
                        .get(d)
                        .is_some_and(|&cn| self.prog.nodes[cn as usize].decreases.is_some())
                    {
                        let eq = self.encode_dialogue_id_eq(idx + 1, false)?;
                        active = self.mgr.or(active, eq)?;
                    }
                }
                let inactive = self.mgr.not(active)?;
                let pinned = self.encode_slot_const(slot, Value::Int(*mlo), false)?;
                let imp = self.mgr.implies(inactive, pinned)?;
                acc = self.mgr.and(acc, imp)?;
            }
        }
        Ok(acc)
    }

    /// Encodes all dialogue `EnterDialogue` and `ChooseDialogue` transition partitions.
    /// Encodes the dialogue portion of a concrete `WorldState` (used by `encode_concrete_state`).
    pub(in crate::bdd) fn encode_concrete_dialogue_state(
        &mut self,
        st: &jaquay_ir::WorldState,
    ) -> Result<Bdd, SymbolicError> {
        let mut acc = TRUE;
        if self.dlg.has_pause_points() {
            let pid = match &st.dialogue {
                None => 0,
                Some(d) => {
                    let pp = DialoguePausePoint {
                        node_id: d.node_id,
                        pc: d.pc,
                        detour_stack: d.detour_stack,
                        entry_node: d.entry_node,
                    };
                    *self.dlg.pause_index.get(&pp).unwrap_or(&0)
                }
            };
            let eq = self.encode_dialogue_id_eq(pid, false)?;
            acc = self.mgr.and(acc, eq)?;
        }
        let tracked = self.dlg.tracked_nodes.clone();
        let vbits = self.dlg.visited_bits.clone();
        for (&nid, &bit) in tracked.iter().zip(vbits.iter()) {
            let lit = if st.visited_nodes.contains(nid as u32) {
                self.mgr.var(2 * bit)?
            } else {
                self.mgr.nvar(2 * bit)?
            };
            acc = self.mgr.and(acc, lit)?;
        }
        let obits = self.dlg.once_bits.clone();
        for (idx, &bit) in obits.iter().enumerate() {
            let lit = if st.once_choices.contains(idx as u32) {
                self.mgr.var(2 * bit)?
            } else {
                self.mgr.nvar(2 * bit)?
            };
            acc = self.mgr.and(acc, lit)?;
        }
        let cnodes = self.dlg.counted_nodes.clone();
        let cslots = self.dlg.visit_count_slots.clone();
        for (&nid, slot) in cnodes.iter().zip(cslots.iter()) {
            let cnt = st.visit_counts.get(nid as usize).copied().unwrap_or(0) as i64;
            let eq = self.encode_slot_const(slot, Value::Int(cnt), false)?;
            acc = self.mgr.and(acc, eq)?;
        }
        let ev_ids = self.dlg.entry_vars.clone();
        let ev_slots = self.dlg.entry_var_slots.clone();
        for (&vid, slot) in ev_ids.iter().zip(ev_slots.iter()) {
            let val = match &st.dialogue {
                Some(d) => d.entry_vars[vid as usize],
                None => self.prog.vars[vid as usize].init,
            };
            let eq = self.encode_slot_const(slot, val, false)?;
            acc = self.mgr.and(acc, eq)?;
        }
        let chk_slots = self.dlg.check_lock_slots.clone();
        for (cid, cs) in chk_slots.iter().enumerate() {
            let lock = st
                .check_locks
                .get(cid)
                .cloned()
                .unwrap_or(CheckLockState::Open);
            match cs {
                CheckLockBddSlot::Passive => {}
                CheckLockBddSlot::Red { status_slot } => {
                    let code = match lock {
                        CheckLockState::Open => 0,
                        CheckLockState::Passed => 1,
                        CheckLockState::LockedPermanent
                        | CheckLockState::LockedAtWatermark(_)
                        | CheckLockState::LockedWithTriggers { .. } => 2,
                    };
                    let eq = self.encode_slot_const(status_slot, Value::Int(code), false)?;
                    acc = self.mgr.and(acc, eq)?;
                }
                CheckLockBddSlot::White {
                    status_slot,
                    wm_slot,
                    wm_lo,
                    bool_trigger_bits,
                    int_trigger_slots,
                    ..
                } => {
                    let (code, wm, bmask, isnaps) = match lock {
                        CheckLockState::Open => (0, *wm_lo, 0u64, Vec::new()),
                        CheckLockState::Passed => (1, *wm_lo, 0u64, Vec::new()),
                        CheckLockState::LockedAtWatermark(w) => (2, w, 0u64, Vec::new()),
                        CheckLockState::LockedWithTriggers {
                            watermark,
                            bool_mask,
                            int_snaps,
                        } => (2, watermark, bool_mask, int_snaps),
                        CheckLockState::LockedPermanent => (2, *wm_lo, 0u64, Vec::new()),
                    };
                    let eq_st = self.encode_slot_const(status_slot, Value::Int(code), false)?;
                    let eq_wm = self.encode_slot_const(wm_slot, Value::Int(wm), false)?;
                    acc = self.mgr.and(acc, eq_st)?;
                    acc = self.mgr.and(acc, eq_wm)?;
                    for (bi, &bit) in bool_trigger_bits.iter().enumerate() {
                        let lit = if code == 2 && ((bmask >> bi) & 1) != 0 {
                            self.mgr.var(2 * bit)?
                        } else {
                            self.mgr.nvar(2 * bit)?
                        };
                        acc = self.mgr.and(acc, lit)?;
                    }
                    for (ii, (tslot, tlo, _)) in int_trigger_slots.iter().enumerate() {
                        let val = if code == 2 {
                            isnaps.get(ii).copied().unwrap_or(*tlo)
                        } else {
                            *tlo
                        };
                        let eq_i = self.encode_slot_const(tslot, Value::Int(val), false)?;
                        acc = self.mgr.and(acc, eq_i)?;
                    }
                }
            }
        }
        if let Some((slot, mlo, _)) = self.dlg.measure_slot.clone() {
            let mval = st
                .dialogue
                .as_ref()
                .and_then(|d| d.entry_measure)
                .unwrap_or(mlo);
            let eq = self.encode_slot_const(&slot, Value::Int(mval), false)?;
            acc = self.mgr.and(acc, eq)?;
        }
        let saved_slots = self.dlg.saved_measure_slots.clone();
        for (d, (slot, mlo, _)) in saved_slots.iter().enumerate() {
            let mval = st
                .dialogue
                .as_ref()
                .and_then(|dlg| dlg.saved_measures.get(d).copied().flatten())
                .unwrap_or(*mlo);
            let eq = self.encode_slot_const(slot, Value::Int(mval), false)?;
            acc = self.mgr.and(acc, eq)?;
        }
        Ok(acc)
    }

    /// Decodes the dialogue components of a state from a bit vector.
    pub(in crate::bdd) fn decode_dialogue_from_bits(
        &self,
        bit_vals: &[bool],
        vars: &[Value],
    ) -> (
        BitSet256,
        BitSet256,
        Option<jaquay_ir::DialogueCursor>,
        Vec<u8>,
        Vec<CheckLockState>,
    ) {
        let mut visited_nodes = BitSet256::EMPTY;
        for (&nid, &bit) in self.dlg.tracked_nodes.iter().zip(self.dlg.visited_bits.iter()) {
            if bit_vals[bit as usize] {
                visited_nodes.set(nid as u32);
            }
        }
        let mut once_choices = BitSet256::EMPTY;
        for (idx, &bit) in self.dlg.once_bits.iter().enumerate() {
            if bit_vals[bit as usize] {
                once_choices.set(idx as u32);
            }
        }
        let mut visit_counts = vec![0u8; self.prog.nodes.len()];
        for (&nid, slot) in self
            .dlg
            .counted_nodes
            .iter()
            .zip(self.dlg.visit_count_slots.iter())
        {
            if let Value::Int(n) = decode_slot(self.prog, slot, bit_vals) {
                visit_counts[nid as usize] = n.clamp(0, 255) as u8;
            }
        }
        let mut check_locks = Vec::with_capacity(self.prog.inline_checks.len());
        for cs in &self.dlg.check_lock_slots {
            match cs {
                CheckLockBddSlot::Passive => check_locks.push(CheckLockState::Open),
                CheckLockBddSlot::Red { status_slot } => {
                    let lock = match decode_slot(self.prog, status_slot, bit_vals) {
                        Value::Int(1) => CheckLockState::Passed,
                        Value::Int(2) => CheckLockState::LockedPermanent,
                        _ => CheckLockState::Open,
                    };
                    check_locks.push(lock);
                }
                CheckLockBddSlot::White {
                    status_slot,
                    wm_slot,
                    bool_trigger_bits,
                    int_trigger_slots,
                    ..
                } => {
                    let lock = match decode_slot(self.prog, status_slot, bit_vals) {
                        Value::Int(1) => CheckLockState::Passed,
                        Value::Int(2) => {
                            let wm = match decode_slot(self.prog, wm_slot, bit_vals) {
                                Value::Int(w) => w,
                                _ => 0,
                            };
                            if bool_trigger_bits.is_empty() && int_trigger_slots.is_empty() {
                                CheckLockState::LockedAtWatermark(wm)
                            } else {
                                let mut bool_mask = 0u64;
                                for (bi, &bit) in bool_trigger_bits.iter().enumerate() {
                                    if bit_vals[bit as usize] {
                                        bool_mask |= 1u64 << bi;
                                    }
                                }
                                let mut int_snaps = Vec::with_capacity(int_trigger_slots.len());
                                for (tslot, _, _) in int_trigger_slots {
                                    let iv = match decode_slot(self.prog, tslot, bit_vals) {
                                        Value::Int(n) => n,
                                        _ => 0,
                                    };
                                    int_snaps.push(iv);
                                }
                                CheckLockState::LockedWithTriggers {
                                    watermark: wm,
                                    bool_mask,
                                    int_snaps,
                                }
                            }
                        }
                        _ => CheckLockState::Open,
                    };
                    check_locks.push(lock);
                }
            }
        }
        let dialogue = if self.dlg.has_pause_points() {
            let mut pid = 0usize;
            for (i, &b) in self.dlg.dialogue_bits.iter().enumerate() {
                if bit_vals[b as usize] {
                    pid |= 1usize << i;
                }
            }
            if pid > 0 && pid <= self.dlg.pause_points.len() {
                let pp = self.dlg.pause_points[pid - 1];
                let mut entry_vars_vec = vars.to_vec();
                for (&vid, slot) in self
                    .dlg
                    .entry_vars
                    .iter()
                    .zip(self.dlg.entry_var_slots.iter())
                {
                    entry_vars_vec[vid as usize] = decode_slot(self.prog, slot, bit_vals);
                }
                let entry_measure = if self.prog.nodes[pp.node_id as usize].decreases.is_some() {
                    self.dlg.measure_slot.as_ref().and_then(|(slot, _, _)| {
                        match decode_slot(self.prog, slot, bit_vals) {
                            Value::Int(n) => Some(n),
                            _ => None,
                        }
                    })
                } else {
                    None
                };
                let callers = detour_stack_caller_nodes(pp.detour_stack);
                let saved_measures: Vec<Option<i64>> = callers
                    .iter()
                    .enumerate()
                    .map(|(d, &cn)| {
                        if self.prog.nodes[cn as usize].decreases.is_some() {
                            self.dlg.saved_measure_slots.get(d).and_then(|(slot, _, _)| {
                                match decode_slot(self.prog, slot, bit_vals) {
                                    Value::Int(n) => Some(n),
                                    _ => None,
                                }
                            })
                        } else {
                            None
                        }
                    })
                    .collect();
                Some(jaquay_ir::DialogueCursor {
                    node_id: pp.node_id,
                    pc: pp.pc,
                    detour_stack: pp.detour_stack,
                    entry_node: pp.entry_node,
                    entry_vars: jaquay_ir::StateVars::from_vec(entry_vars_vec),
                    entry_measure,
                    saved_measures,
                })
            } else {
                None
            }
        } else {
            None
        };
        (visited_nodes, once_choices, dialogue, visit_counts, check_locks)
    }

    pub(crate) fn encode_concrete_state(&mut self, st: &WorldState) -> Result<Bdd, SymbolicError> {
        let slots = self.slots.clone();
        let mut acc = TRUE;
        for (slot, &val) in slots.iter().zip(st.vars.iter()) {
            let c = self.encode_slot_const(slot, val, false)?;
            acc = self.mgr.and(acc, c)?;
        }
        let dlg_bdd = self.encode_concrete_dialogue_state(st)?;
        self.mgr.and(acc, dlg_bdd)
    }

    pub(crate) fn decode_state_from_bdd(&self, state_bdd: Bdd) -> Option<WorldState> {
        let assign = self.mgr.sat_one(state_bdd)?;
        let mut bit_vals = vec![false; self.num_state_bits];
        for (v, val) in assign {
            if v & 1 == 0 {
                let idx = (v / 2) as usize;
                if idx < bit_vals.len() {
                    bit_vals[idx] = val;
                }
            }
        }
        let vars: Vec<Value> = self
            .slots
            .iter()
            .map(|slot| decode_slot(self.prog, slot, &bit_vals))
            .collect();
        let (visited_nodes, once_choices, dialogue, visit_counts, check_locks) =
            self.decode_dialogue_from_bits(&bit_vals, &vars);
        Some(WorldState {
            vars: jaquay_ir::StateVars::from_vec(vars),
            visited_nodes,
            once_choices,
            dialogue,
            visit_counts,
            check_locks,
        })
    }

    pub(crate) fn decode_pre_post_from_bdd(&self, trans_bdd: Bdd, part: &TransPartition) -> Option<(WorldState, WorldState)> {
        let assign = self.mgr.sat_one(trans_bdd)?;
        let mut curr_bits = vec![false; self.num_state_bits];
        let mut next_bits = vec![false; self.num_state_bits];
        let mut next_set = vec![false; self.num_state_bits];
        for (v, val) in assign {
            let idx = (v / 2) as usize;
            if idx < self.num_state_bits {
                if v & 1 == 0 {
                    curr_bits[idx] = val;
                } else {
                    next_bits[idx] = val;
                    next_set[idx] = true;
                }
            }
        }
        // Unmodified bits keep their `curr` value!
        for idx in 0..self.num_state_bits {
            if !part.mod_bits_set.contains(&(idx as u32)) && !next_set[idx] {
                next_bits[idx] = curr_bits[idx];
            }
        }
        let pre_vars: Vec<Value> = self
            .slots
            .iter()
            .map(|slot| decode_slot(self.prog, slot, &curr_bits))
            .collect();
        let post_vars: Vec<Value> = self
            .slots
            .iter()
            .map(|slot| decode_slot(self.prog, slot, &next_bits))
            .collect();
        let (pre_vis, pre_once, pre_dlg, pre_vc, pre_chk) =
            self.decode_dialogue_from_bits(&curr_bits, &pre_vars);
        let (post_vis, post_once, post_dlg, post_vc, post_chk) =
            self.decode_dialogue_from_bits(&next_bits, &post_vars);
        Some((
            WorldState {
                vars: jaquay_ir::StateVars::from_vec(pre_vars),
                visited_nodes: pre_vis,
                once_choices: pre_once,
                dialogue: pre_dlg,
                visit_counts: pre_vc,
                check_locks: pre_chk,
            },
            WorldState {
                vars: jaquay_ir::StateVars::from_vec(post_vars),
                visited_nodes: post_vis,
                once_choices: post_once,
                dialogue: post_dlg,
                visit_counts: post_vc,
                check_locks: post_chk,
            },
        ))
    }
}
