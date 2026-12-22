//! Symbolic image/pre-image, reachable fixed points, CTL model checking, and witness extraction.

use super::model::*;
use super::{Bdd, FALSE, SymbolicError, TRUE};
use crate::TraceStep;
use jaquay_ir::{
    EvalCtx, IrChainStage, IrCtlFormula, IrExpr, TransitionLabel, WorldState, eval_bool_with_nav,
    expr_uses_nav, open_nav_adjacency, passives_fired_by_ambient, passives_fired_by_dialogue_step,
    replay_trace_from, step_all_enabled,
};

pub(super) type ExtractedTrace = (
    Option<WorldState>,
    Option<WorldState>,
    Vec<TransitionLabel>,
);

impl<'a> SymbolicModel<'a> {
    // --- Symbolic Image & CTL Operations ---

    pub(super) fn post_image(&mut self, states: Bdd) -> Result<Bdd, SymbolicError> {
        if states == FALSE {
            return Ok(FALSE);
        }
        let mut acc = FALSE;
        for i in 0..self.partitions.len() {
            let rel = self.partitions[i].rel;
            let cube = self.partitions[i].mod_curr_cube;
            let img_next = self.mgr.and_exists(states, rel, cube)?;
            if img_next == FALSE {
                continue;
            }
            let img_curr = self.mgr.rename_next_to_curr(img_next)?;
            acc = self.mgr.or(acc, img_curr)?;
        }
        self.mgr.and(acc, self.valid_domain)
    }

    pub(super) fn pre_image(&mut self, target: Bdd) -> Result<Bdd, SymbolicError> {
        if target == FALSE {
            return Ok(FALSE);
        }
        let mut acc = FALSE;
        for i in 0..self.partitions.len() {
            let rel = self.partitions[i].rel;
            let cube = self.partitions[i].mod_next_cube;
            let mod_bits = self.partitions[i].mod_bits_set.clone();
            let target_next = self.mgr.rename_curr_to_next_masked(target, &mod_bits)?;
            let pre_i = self.mgr.and_exists(rel, target_next, cube)?;
            acc = self.mgr.or(acc, pre_i)?;
        }
        self.mgr.and(acc, self.valid_domain)
    }

    pub(crate) fn pre_image_partition_indices(
        &mut self,
        indices: &[usize],
        target: Bdd,
    ) -> Result<Bdd, SymbolicError> {
        if target == FALSE || indices.is_empty() {
            return Ok(FALSE);
        }
        let mut acc = FALSE;
        for &i in indices {
            let rel = self.partitions[i].rel;
            let cube = self.partitions[i].mod_next_cube;
            let mod_bits = self.partitions[i].mod_bits_set.clone();
            let target_next = self.mgr.rename_curr_to_next_masked(target, &mod_bits)?;
            let pre_i = self.mgr.and_exists(rel, target_next, cube)?;
            acc = self.mgr.or(acc, pre_i)?;
        }
        self.mgr.and(acc, self.valid_domain)
    }

    /// Computes exact layered reachable sets from an arbitrary initial state BDD `init_bdd`.
    pub(crate) fn compute_reachable_from(
        &mut self,
        init_bdd: Bdd,
    ) -> Result<(Bdd, Vec<Bdd>), SymbolicError> {
        let mut reached = init_bdd;
        let mut frontier = init_bdd;
        let mut layers = vec![init_bdd];
        while frontier != FALSE {
            let img = self.post_image(frontier)?;
            let not_reached = self.mgr.not(reached)?;
            let new_states = self.mgr.and(img, not_reached)?;
            if new_states == FALSE {
                break;
            }
            reached = self.mgr.or(reached, new_states)?;
            layers.push(new_states);
            frontier = new_states;
        }
        Ok((reached, layers))
    }

    /// Exact layered backward reachability `EF(target)` restricted to `reached`.
    /// Returns `(union, layers)` where `layers[0] = target & reached` and `layers[d]`
    /// contains states in `reached` at exact shortest distance `d` from `layers[0]`.
    pub(crate) fn ef_restricted_layers(
        &mut self,
        target: Bdd,
        reached: Bdd,
    ) -> Result<(Bdd, Vec<Bdd>), SymbolicError> {
        let mut z = self.mgr.and(target, reached)?;
        if z == FALSE {
            return Ok((FALSE, Vec::new()));
        }
        let mut layers = vec![z];
        let mut frontier = z;
        while frontier != FALSE {
            let pre = self.pre_image(frontier)?;
            let pre_r = self.mgr.and(pre, reached)?;
            let not_z = self.mgr.not(z)?;
            let fresh = self.mgr.and(pre_r, not_z)?;
            if fresh == FALSE {
                break;
            }
            z = self.mgr.or(z, fresh)?;
            layers.push(fresh);
            frontier = fresh;
        }
        Ok((z, layers))
    }

    /// Computes exact layered reachable sets `layers[0] = Init`, `layers[k] = newly reached at depth k`,
    /// returning `(R_union, layers)`.
    pub(crate) fn compute_reachable(&mut self) -> Result<(Bdd, Vec<Bdd>), SymbolicError> {
        let init = self.init;
        self.compute_reachable_from(init)
    }

    pub(crate) fn eval_state_pred(&mut self, expr: &IrExpr) -> Result<Bdd, SymbolicError> {
        let curr = self.curr_state_sym_vars()?;
        let mut err = FALSE;
        let b = self.eval_bool_expr(expr, &curr, None, &curr, &[], &[], TRUE, &mut err)?;
        let n_err = self.mgr.not(err)?;
        let safe_b = self.mgr.and(b, n_err)?;
        self.mgr.and(safe_b, self.valid_domain)
    }

    /// Symbolic CTL fixed-point evaluator restricted to `reached`, matching `eval_ctl_set_batch`
    /// (including terminal-state stuttering semantics for `EG`, `AF`, `AU`).
    pub(super) fn eval_ctl(
        &mut self,
        formula: &IrCtlFormula,
        reached: Bdd,
        has_succ: Bdd,
    ) -> Result<Bdd, SymbolicError> {
        match formula {
            IrCtlFormula::Atom(e) => {
                let p = self.eval_state_pred(e)?;
                self.mgr.and(reached, p)
            }
            IrCtlFormula::Not(a) => {
                let sa = self.eval_ctl(a, reached, has_succ)?;
                let nsa = self.mgr.not(sa)?;
                self.mgr.and(reached, nsa)
            }
            IrCtlFormula::And(a, b) => {
                let sa = self.eval_ctl(a, reached, has_succ)?;
                let sb = self.eval_ctl(b, reached, has_succ)?;
                self.mgr.and(sa, sb)
            }
            IrCtlFormula::Or(a, b) => {
                let sa = self.eval_ctl(a, reached, has_succ)?;
                let sb = self.eval_ctl(b, reached, has_succ)?;
                self.mgr.or(sa, sb)
            }
            IrCtlFormula::Implies(a, b) => {
                let sa = self.eval_ctl(a, reached, has_succ)?;
                let sb = self.eval_ctl(b, reached, has_succ)?;
                let nsa = self.mgr.not(sa)?;
                let imp = self.mgr.or(nsa, sb)?;
                self.mgr.and(reached, imp)
            }
            IrCtlFormula::EX(phi) => {
                // EX phi === (has_succ & Pre(phi)) | (!has_succ & phi) within reached
                let p = self.eval_ctl(phi, reached, has_succ)?;
                let pre = self.pre_image(p)?;
                let with_succ = self.mgr.and(has_succ, pre)?;
                let no_succ = self.mgr.not(has_succ)?;
                let term_ok = self.mgr.and(no_succ, p)?;
                let res = self.mgr.or(with_succ, term_ok)?;
                self.mgr.and(reached, res)
            }
            IrCtlFormula::AX(phi) => {
                // AX phi === (has_succ & !Pre(R & !phi)) | (!has_succ & phi) within reached
                let p = self.eval_ctl(phi, reached, has_succ)?;
                let np = self.mgr.not(p)?;
                let r_np = self.mgr.and(reached, np)?;
                let pre_bad = self.pre_image(r_np)?;
                let all_ok = self.mgr.not(pre_bad)?;
                let with_succ = self.mgr.and(has_succ, all_ok)?;
                let no_succ = self.mgr.not(has_succ)?;
                let term_ok = self.mgr.and(no_succ, p)?;
                let res = self.mgr.or(with_succ, term_ok)?;
                self.mgr.and(reached, res)
            }
            IrCtlFormula::EF(phi) => {
                let mut z = self.eval_ctl(phi, reached, has_succ)?;
                loop {
                    let pre = self.pre_image(z)?;
                    let r_pre = self.mgr.and(reached, pre)?;
                    let next_z = self.mgr.or(z, r_pre)?;
                    if next_z == z {
                        return Ok(z);
                    }
                    z = next_z;
                }
            }
            IrCtlFormula::AG(phi) => {
                // AG phi === R & !EF(R & !phi)
                let p = self.eval_ctl(phi, reached, has_succ)?;
                let np = self.mgr.not(p)?;
                let mut bad = self.mgr.and(reached, np)?;
                loop {
                    let pre = self.pre_image(bad)?;
                    let r_pre = self.mgr.and(reached, pre)?;
                    let next_bad = self.mgr.or(bad, r_pre)?;
                    if next_bad == bad {
                        break;
                    }
                    bad = next_bad;
                }
                let nbad = self.mgr.not(bad)?;
                self.mgr.and(reached, nbad)
            }
            IrCtlFormula::EU(phi, psi) => {
                let p = self.eval_ctl(phi, reached, has_succ)?;
                let mut z = self.eval_ctl(psi, reached, has_succ)?;
                loop {
                    let pre = self.pre_image(z)?;
                    let p_pre = self.mgr.and(p, pre)?;
                    let next_z = self.mgr.or(z, p_pre)?;
                    if next_z == z {
                        return Ok(z);
                    }
                    z = next_z;
                }
            }
            IrCtlFormula::EG(phi) => {
                // GFP: Z = (R & phi) & (!has_succ | Pre(Z))
                let no_succ = self.mgr.not(has_succ)?;
                let mut z = self.eval_ctl(phi, reached, has_succ)?;
                loop {
                    let pre = self.pre_image(z)?;
                    let keep = self.mgr.or(no_succ, pre)?;
                    let next_z = self.mgr.and(z, keep)?;
                    if next_z == z {
                        return Ok(z);
                    }
                    z = next_z;
                }
            }
            IrCtlFormula::AF(phi) => {
                // LFP: Z = (R & phi) | (R & has_succ & !Pre(R & !Z))
                let mut z = self.eval_ctl(phi, reached, has_succ)?;
                loop {
                    let nz = self.mgr.not(z)?;
                    let r_nz = self.mgr.and(reached, nz)?;
                    let pre_bad = self.pre_image(r_nz)?;
                    let all_in_z = self.mgr.not(pre_bad)?;
                    let step = self.mgr.and(has_succ, all_in_z)?;
                    let next_z = self.mgr.or(z, step)?;
                    if next_z == z {
                        return Ok(z);
                    }
                    z = next_z;
                }
            }
            IrCtlFormula::AU(phi, psi) => {
                // LFP: Z = (R & psi) | (R & phi & has_succ & !Pre(R & !Z))
                let p = self.eval_ctl(phi, reached, has_succ)?;
                let p_has_succ = self.mgr.and(p, has_succ)?;
                let mut z = self.eval_ctl(psi, reached, has_succ)?;
                loop {
                    let nz = self.mgr.not(z)?;
                    let r_nz = self.mgr.and(reached, nz)?;
                    let pre_bad = self.pre_image(r_nz)?;
                    let all_in_z = self.mgr.not(pre_bad)?;
                    let step = self.mgr.and(p_has_succ, all_in_z)?;
                    let next_z = self.mgr.or(z, step)?;
                    if next_z == z {
                        return Ok(z);
                    }
                    z = next_z;
                }
            }
            IrCtlFormula::EW(phi, psi) => {
                let eu = self.eval_ctl(
                    &IrCtlFormula::EU(phi.clone(), psi.clone()),
                    reached,
                    has_succ,
                )?;
                let eg = self.eval_ctl(&IrCtlFormula::EG(phi.clone()), reached, has_succ)?;
                self.mgr.or(eu, eg)
            }
            IrCtlFormula::AW(phi, psi) => {
                let neg_q = IrCtlFormula::Not(psi.clone());
                let neg_p_and_neg_q = IrCtlFormula::And(
                    Box::new(IrCtlFormula::Not(phi.clone())),
                    Box::new(IrCtlFormula::Not(psi.clone())),
                );
                let bad = self.eval_ctl(
                    &IrCtlFormula::EU(Box::new(neg_q), Box::new(neg_p_and_neg_q)),
                    reached,
                    has_succ,
                )?;
                let nbad = self.mgr.not(bad)?;
                self.mgr.and(reached, nbad)
            }
            IrCtlFormula::ER(phi, psi) => {
                let p_and_q = IrCtlFormula::And(phi.clone(), psi.clone());
                let eu = self.eval_ctl(
                    &IrCtlFormula::EU(psi.clone(), Box::new(p_and_q)),
                    reached,
                    has_succ,
                )?;
                let eg = self.eval_ctl(&IrCtlFormula::EG(psi.clone()), reached, has_succ)?;
                self.mgr.or(eu, eg)
            }
            IrCtlFormula::AR(phi, psi) => {
                let bad = self.eval_ctl(
                    &IrCtlFormula::EU(
                        Box::new(IrCtlFormula::Not(phi.clone())),
                        Box::new(IrCtlFormula::Not(psi.clone())),
                    ),
                    reached,
                    has_succ,
                )?;
                let nbad = self.mgr.not(bad)?;
                self.mgr.and(reached, nbad)
            }
        }
    }

    /// Reconstructs a shortest concrete `(root_state, target_state, labels)` trace from `Init`
    /// to a state in `target` using the layered reachability frontiers.
    pub(crate) fn extract_trace_to(
        &mut self,
        layers: &[Bdd],
        target: Bdd,
    ) -> Result<ExtractedTrace, SymbolicError> {
        let mut hit_layer = None;
        let mut hit_set = FALSE;
        for (k, &layer) in layers.iter().enumerate() {
            let inter = self.mgr.and(layer, target)?;
            if inter != FALSE {
                hit_layer = Some(k);
                hit_set = inter;
                break;
            }
        }
        let Some(k) = hit_layer else {
            return Ok((None, None, Vec::new()));
        };
        let Some(mut cur_state) = self.decode_state_from_bdd(hit_set) else {
            return Ok((None, None, Vec::new()));
        };
        let final_state = cur_state.clone();
        let mut rev_states = vec![cur_state.clone()];
        for j in (0..k).rev() {
            let cur_bdd = self.encode_concrete_state(&cur_state)?;
            let pre = self.pre_image(cur_bdd)?;
            let cand = self.mgr.and(pre, layers[j])?;
            let Some(prev_state) = self.decode_state_from_bdd(cand) else {
                break;
            };
            rev_states.push(prev_state.clone());
            cur_state = prev_state;
        }
        rev_states.reverse();
        let root_state = rev_states.first().cloned();

        // Match concrete `TransitionLabel`s forward from `root_state` along the decoded symbolic
        // state projection so full concrete `DialogueCursor.entry_vars` stays exact for replay.
        let mut labels = Vec::with_capacity(rev_states.len().saturating_sub(1));
        if let Some(mut cur_concrete) = root_state.clone() {
            for target_st in rev_states.iter().skip(1) {
                let steps = step_all_enabled(self.prog, &cur_concrete);
                if let Some(step) = steps
                    .into_iter()
                    .find(|s| s.violation.is_none() && self.matches_symbolic_state(&s.next_state, target_st))
                {
                    labels.push(step.label);
                    cur_concrete = step.next_state;
                } else {
                    break;
                }
            }
            return Ok((root_state, Some(cur_concrete), labels));
        }
        Ok((root_state, Some(final_state), labels))
    }

    fn matches_symbolic_state(&self, concrete: &WorldState, decoded: &WorldState) -> bool {
        if concrete.vars != decoded.vars
            || concrete.visited_nodes != decoded.visited_nodes
            || concrete.once_choices != decoded.once_choices
            || concrete.visit_counts != decoded.visit_counts
            || concrete.check_locks != decoded.check_locks
        {
            return false;
        }
        match (&concrete.dialogue, &decoded.dialogue) {
            (None, None) => true,
            (Some(c), Some(d)) => {
                c.node_id == d.node_id
                    && c.pc == d.pc
                    && c.detour_stack == d.detour_stack
                    && c.entry_node == d.entry_node
                    && c.entry_measure == d.entry_measure
                    && c.saved_measures == d.saved_measures
                    && self
                        .dlg
                        .entry_vars
                        .iter()
                        .all(|&vid| c.entry_vars[vid as usize] == d.entry_vars[vid as usize])
            }
            _ => false,
        }
    }

    /// Extracts a concrete kernel-replayed witness trace `(root_state, labels)` for a
    /// satisfiable multi-stage skill chain (`can_finish[0] != FALSE`), stepping across
    /// `layers_b` for the prefix, matching each concrete stage (ambient or dialogue step),
    /// descending `ef_layers[j]` for shortest inter-stage connectors, and independently
    /// verifying the resulting trace with `jaquay_ir::replay_trace_from`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn extract_chain_witness(
        &mut self,
        build_roots: &[WorldState],
        forward_layers: &[Bdd],
        ambient_node_ids: &[u16],
        stages: &[IrChainStage],
        can_finish: &[Bdd],
        after_ok: &[Bdd],
        ef_layers: &[Vec<Bdd>],
    ) -> Result<(WorldState, Vec<TransitionLabel>), SymbolicError> {
        let k = stages.len();
        if k == 0 {
            return Err(SymbolicError::Unsupported(
                "cannot extract symbolic witness for empty chain".into(),
            ));
        }

        let (root_opt, cur_opt, mut labels) =
            self.extract_trace_to(forward_layers, can_finish[0])?;
        let (Some(root_state), Some(mut cur_concrete)) = (root_opt, cur_opt) else {
            return Err(SymbolicError::Unsupported(
                "symbolic chain witness extraction failed to decode build prefix".into(),
            ));
        };
        if !build_roots.contains(&root_state) {
            return Err(SymbolicError::Unsupported(
                "symbolic chain witness root does not belong to build initial states".into(),
            ));
        }

        let mut cur_bdd = self.encode_concrete_state(&cur_concrete)?;
        if self.mgr.and(cur_bdd, can_finish[0])? == FALSE {
            return Err(SymbolicError::Unsupported(
                "symbolic chain witness prefix did not reach stage 1 satisfiable set".into(),
            ));
        }

        for j in 0..k {
            match &stages[j] {
                IrChainStage::StatePred { expr, .. } => {
                    let nav = if expr_uses_nav(expr) {
                        open_nav_adjacency(self.prog, &cur_concrete).ok()
                    } else {
                        None
                    };
                    let ok = eval_bool_with_nav(
                        expr,
                        EvalCtx::new(self.prog, &cur_concrete),
                        nav.as_deref(),
                    )
                    .unwrap_or(false);
                    if !ok {
                        return Err(SymbolicError::Unsupported(format!(
                            "symbolic chain witness failed concrete StatePred check at stage {}",
                            j + 1
                        )));
                    }
                }
                IrChainStage::PassiveCheck { passive_ids, .. } => {
                    let ambient_fires = cur_concrete.dialogue.is_none()
                        && ambient_node_ids.iter().any(|&anid| {
                            passives_fired_by_ambient(self.prog, &cur_concrete, anid)
                                .iter()
                                .any(|pid| passive_ids.contains(pid))
                        });
                    let stays_after_ok = self.mgr.and(cur_bdd, after_ok[j])? != FALSE;

                    if !(ambient_fires && stays_after_ok) {
                        let steps = step_all_enabled(self.prog, &cur_concrete);
                        let mut best: Option<(usize, TransitionLabel, WorldState, Bdd)> = None;
                        for step in steps {
                            if step.violation.is_some() {
                                continue;
                            }
                            if !matches!(
                                step.label,
                                TransitionLabel::EnterDialogue { .. }
                                    | TransitionLabel::ChooseDialogue { .. }
                            ) {
                                continue;
                            }
                            let fired =
                                passives_fired_by_dialogue_step(self.prog, &cur_concrete, &step.label);
                            if !fired.iter().any(|pid| passive_ids.contains(pid)) {
                                continue;
                            }
                            let next_bdd = self.encode_concrete_state(&step.next_state)?;
                            if self.mgr.and(next_bdd, after_ok[j])? == FALSE {
                                continue;
                            }
                            let dist = if j + 1 < k {
                                let mut d_found = usize::MAX;
                                for (d, &layer) in ef_layers[j].iter().enumerate() {
                                    if self.mgr.and(next_bdd, layer)? != FALSE {
                                        d_found = d;
                                        break;
                                    }
                                }
                                d_found
                            } else {
                                0
                            };
                            if best.as_ref().is_none_or(|(bd, _, _, _)| dist < *bd) {
                                best = Some((dist, step.label, step.next_state, next_bdd));
                                if dist == 0 {
                                    break;
                                }
                            }
                        }
                        let Some((_, lbl, next_st, next_bdd)) = best else {
                            return Err(SymbolicError::Unsupported(format!(
                                "symbolic chain witness failed to match concrete PassiveCheck step at stage {}",
                                j + 1
                            )));
                        };
                        labels.push(lbl);
                        cur_concrete = next_st;
                        cur_bdd = next_bdd;
                    }
                }
            }

            if j + 1 < k {
                let mut dist_opt = None;
                for (d, &layer) in ef_layers[j].iter().enumerate() {
                    if self.mgr.and(cur_bdd, layer)? != FALSE {
                        dist_opt = Some(d);
                        break;
                    }
                }
                let Some(mut d) = dist_opt else {
                    return Err(SymbolicError::Unsupported(format!(
                        "symbolic chain witness post-stage {} state not in backward EF layers",
                        j + 1
                    )));
                };
                while d > 0 {
                    let post = self.post_image(cur_bdd)?;
                    let cand = self.mgr.and(post, ef_layers[j][d - 1])?;
                    let Some(next_decoded) = self.decode_state_from_bdd(cand) else {
                        return Err(SymbolicError::Unsupported(format!(
                            "symbolic chain witness failed to decode hop from stage {} at distance {d}",
                            j + 1
                        )));
                    };
                    let steps = step_all_enabled(self.prog, &cur_concrete);
                    let Some(step) = steps.into_iter().find(|s| {
                        s.violation.is_none()
                            && self.matches_symbolic_state(&s.next_state, &next_decoded)
                    }) else {
                        return Err(SymbolicError::Unsupported(format!(
                            "symbolic chain witness failed to match concrete hop from stage {} at distance {d}",
                            j + 1
                        )));
                    };
                    labels.push(step.label);
                    cur_concrete = step.next_state;
                    cur_bdd = self.encode_concrete_state(&cur_concrete)?;
                    d -= 1;
                }
            }
        }

        // Hard-Core Invariant I5 / I-Build2 / I-SymBuild1: independently replay witness from root.
        match replay_trace_from(self.prog, &root_state, &labels) {
            Ok((_, None)) => Ok((root_state, labels)),
            Ok((_, Some(viol))) => Err(SymbolicError::Unsupported(format!(
                "symbolic chain witness replay hit contract violation: {viol:?}"
            ))),
            Err(e) => Err(SymbolicError::Unsupported(format!(
                "symbolic chain witness failed kernel replay: {e}"
            ))),
        }
    }

    pub(crate) fn format_and_verify_trace(
        &self,
        root_state: Option<&WorldState>,
        labels: &[TransitionLabel],
        expect_violation: bool,
    ) -> (Vec<TraceStep>, bool) {
        let fallback = self.prog.initial_state();
        let start = root_state.unwrap_or(&fallback);
        let replayed = match replay_trace_from(self.prog, start, labels) {
            Ok((_, viol)) => {
                if expect_violation {
                    viol.is_some()
                } else {
                    viol.is_none()
                }
            }
            Err(_) => false,
        };
        let mut trace = Vec::new();
        let mut cur = start.clone();
        trace.push(TraceStep {
            action: "<init>".into(),
            state_summary: self.prog.format_state(&cur),
        });
        for lbl in labels {
            let enabled = step_all_enabled(self.prog, &cur);
            if let Some(m) = enabled.into_iter().find(|s| &s.label == lbl) {
                cur = m.next_state;
                trace.push(TraceStep {
                    action: self.prog.format_label(lbl),
                    state_summary: self.prog.format_state(&cur),
                });
            } else {
                trace.push(TraceStep {
                    action: format!("{} [REPLAY MISMATCH]", self.prog.format_label(lbl)),
                    state_summary: self.prog.format_state(&cur),
                });
                break;
            }
        }
        (trace, replayed)
    }
}
