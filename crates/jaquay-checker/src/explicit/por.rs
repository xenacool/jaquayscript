//! Sound Ample-Set Partial-Order Reduction (POR) satisfying Peled's C0–C3 + Gerth's branching
//! condition (`|ample(s)| == 1` invisible, globally independent, non-cycle-closing).
//!
//! Because every reduced expansion picks a deterministic singleton `{t}` that:
//! - (C0) is non-empty whenever `enabled(s)` is non-empty,
//! - (C1) is globally independent of every other action, NavMap move, and dialogue entry
//!   (disjoint static read/write sets computed from `modifies_mask` + expression reads),
//! - (C2) is invisible to all properties (its `writes` mask is disjoint from `visible_vars`,
//!   not observed by any `transition_invariant`, and not referenced by any `fairness` clause),
//! - (C3) does not close a cycle on the active DFS stack, and
//! - (Gerth C_branch) has cardinality 1 (cannot lose branching choices in `AG EF` / CTL),
//!
//! it preserves safety invariants, transition invariants, deadlocks, CTL (`no_softlock`,
//! `AG`, `EF`, `EU`, `AU`), AND stuttering-invariant LTL!

use jaquay_ir::{
    BitSet256, CompiledProgram, DialogueInstr, IrActionStmt, IrCtlFormula, IrExpr, IrLtlProp,
    IrProperty, TransitionLabel,
};

/// Static read/write independence & visibility profile for `prog`.
#[derive(Debug, Clone)]
pub struct PorProfile {
    /// For each action `aid`, bitmask of state variables written (`modifies_mask`).
    pub action_writes: Vec<BitSet256>,
    /// For each action `aid`, bitmask of state variables read in `requires`, `ensures`, `body`.
    pub action_reads: Vec<BitSet256>,
    /// True if action `aid` is a sound global singleton ample-set candidate (C1 + C2 globally!).
    pub action_ample_eligible: Vec<bool>,
    /// True if action `aid` is a sound singleton ample-set candidate whenever `loc` is frozen
    /// at the current state (no enabled `Move`, and no enabled step writes `loc` or `nav_reads`).
    pub action_loc_frozen_eligible: Vec<bool>,
    /// Bitmask of `loc` variable only.
    pub loc_mask: BitSet256,
    /// Bitmask of `loc` + any variable read by NavMap edge guards.
    pub loc_and_nav_mask: BitSet256,
}

fn expr_reads(e: &IrExpr, acc: &mut BitSet256) {
    *acc |= e.read_var_mask();
}

fn expr_reads_at(e: &IrExpr) -> bool {
    e.any_node(|n| matches!(n, IrExpr::At(_)))
}

fn expr_uses_special(e: &IrExpr) -> bool {
    e.any_node(|n| {
        matches!(
            n,
            IrExpr::Adjacent(_, _)
                | IrExpr::Reachable(_, _)
                | IrExpr::CanReach(_)
                | IrExpr::Visited(_)
                | IrExpr::AtNode(_)
                | IrExpr::InDialogue
                | IrExpr::Enabled(_)
                | IrExpr::VisitCount(_)
        )
    })
}

fn stmts_reads_and_nondet(stmts: &[IrActionStmt], reads: &mut BitSet256, has_branching: &mut bool) {
    for s in stmts {
        match s {
            IrActionStmt::Assign { expr, .. } => expr_reads(expr, reads),
            IrActionStmt::AssignIndex { key, expr, .. } => {
                expr_reads(key, reads);
                expr_reads(expr, reads);
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                expr_reads(cond, reads);
                stmts_reads_and_nondet(then_body, reads, has_branching);
                stmts_reads_and_nondet(else_body, reads, has_branching);
            }
            IrActionStmt::Choose {
                cond,
                body,
                else_body,
                ..
            }
            | IrActionStmt::Sample {
                cond,
                body,
                else_body,
                ..
            } => {
                *has_branching = true;
                if let Some(c) = cond {
                    expr_reads(c, reads);
                }
                stmts_reads_and_nondet(body, reads, has_branching);
                if let Some(eb) = else_body {
                    stmts_reads_and_nondet(eb, reads, has_branching);
                }
            }
            IrActionStmt::Nondet { branches } | IrActionStmt::MatchOutcome { arms: branches } => {
                *has_branching = true;
                for (_, b) in branches {
                    stmts_reads_and_nondet(b, reads, has_branching);
                }
            }
            IrActionStmt::Assert(e) | IrActionStmt::Assume(e) => expr_reads(e, reads),
            IrActionStmt::Emit { args, .. } => {
                for a in args {
                    if let jaquay_ir::IrEmitArg::Expr { expr, .. } = a {
                        expr_reads(expr, reads);
                    }
                }
            }
            IrActionStmt::RecordMatchArm { .. } | IrActionStmt::UncoveredMatch { .. } => {}
        }
    }
}

fn ctl_reads(f: &IrCtlFormula, acc: &mut BitSet256) {
    match f {
        IrCtlFormula::Atom(e) => expr_reads(e, acc),
        IrCtlFormula::Not(a)
        | IrCtlFormula::EX(a)
        | IrCtlFormula::AX(a)
        | IrCtlFormula::EF(a)
        | IrCtlFormula::AF(a)
        | IrCtlFormula::EG(a)
        | IrCtlFormula::AG(a) => ctl_reads(a, acc),
        IrCtlFormula::And(a, b)
        | IrCtlFormula::Or(a, b)
        | IrCtlFormula::Implies(a, b)
        | IrCtlFormula::EU(a, b)
        | IrCtlFormula::AU(a, b)
        | IrCtlFormula::EW(a, b)
        | IrCtlFormula::AW(a, b)
        | IrCtlFormula::ER(a, b)
        | IrCtlFormula::AR(a, b) => {
            ctl_reads(a, acc);
            ctl_reads(b, acc);
        }
    }
}

fn ctl_uses_next(f: &IrCtlFormula) -> bool {
    match f {
        IrCtlFormula::Atom(_) => false,
        IrCtlFormula::EX(_) | IrCtlFormula::AX(_) => true,
        IrCtlFormula::Not(a)
        | IrCtlFormula::EF(a)
        | IrCtlFormula::AF(a)
        | IrCtlFormula::EG(a)
        | IrCtlFormula::AG(a) => ctl_uses_next(a),
        IrCtlFormula::And(a, b)
        | IrCtlFormula::Or(a, b)
        | IrCtlFormula::Implies(a, b)
        | IrCtlFormula::EU(a, b)
        | IrCtlFormula::AU(a, b)
        | IrCtlFormula::EW(a, b)
        | IrCtlFormula::AW(a, b)
        | IrCtlFormula::ER(a, b)
        | IrCtlFormula::AR(a, b) => ctl_uses_next(a) || ctl_uses_next(b),
    }
}

fn ltl_reads(f: &jaquay_ir::IrLtlFormula, acc: &mut BitSet256) {
    use jaquay_ir::IrLtlFormula;
    match f {
        IrLtlFormula::Atom(e) => expr_reads(e, acc),
        IrLtlFormula::Not(a)
        | IrLtlFormula::Next(a)
        | IrLtlFormula::Always(a)
        | IrLtlFormula::Eventually(a) => ltl_reads(a, acc),
        IrLtlFormula::And(a, b)
        | IrLtlFormula::Or(a, b)
        | IrLtlFormula::Implies(a, b)
        | IrLtlFormula::Iff(a, b)
        | IrLtlFormula::Until(a, b)
        | IrLtlFormula::WeakUntil(a, b)
        | IrLtlFormula::Release(a, b)
        | IrLtlFormula::LeadsTo(a, b) => {
            ltl_reads(a, acc);
            ltl_reads(b, acc);
        }
    }
}

fn ltl_uses_next(f: &jaquay_ir::IrLtlFormula) -> bool {
    use jaquay_ir::IrLtlFormula;
    match f {
        IrLtlFormula::Atom(_) => false,
        IrLtlFormula::Next(_) => true,
        IrLtlFormula::Not(a) | IrLtlFormula::Always(a) | IrLtlFormula::Eventually(a) => {
            ltl_uses_next(a)
        }
        IrLtlFormula::And(a, b)
        | IrLtlFormula::Or(a, b)
        | IrLtlFormula::Implies(a, b)
        | IrLtlFormula::Iff(a, b)
        | IrLtlFormula::Until(a, b)
        | IrLtlFormula::WeakUntil(a, b)
        | IrLtlFormula::Release(a, b)
        | IrLtlFormula::LeadsTo(a, b) => ltl_uses_next(a) || ltl_uses_next(b),
    }
}

impl PorProfile {
    pub fn analyze(prog: &CompiledProgram) -> Self {
        let loc_mask = prog
            .loc_var_id
            .map(|id| BitSet256::singleton(id as u32))
            .unwrap_or(BitSet256::EMPTY);

        // 1. Collect all variables read by NavMap guards
        let mut nav_reads = loc_mask;
        for e in &prog.nav_edges {
            expr_reads(&e.guard, &mut nav_reads);
        }

        // 2. Collect all variables read or written by any Dialogue node
        let mut dialogue_rw = BitSet256::EMPTY;
        for node in &prog.nodes {
            dialogue_rw |= node.modifies_mask;
            if node.location.is_some() {
                dialogue_rw |= loc_mask;
            }
            for clause in &node.requires {
                expr_reads(&clause.expr, &mut dialogue_rw);
            }
            if let Some(e) = &node.ensures {
                expr_reads(e, &mut dialogue_rw);
            }
            if let Some(d) = &node.decreases {
                expr_reads(d, &mut dialogue_rw);
            }
            for instr in &node.instrs {
                match instr {
                    DialogueInstr::Line { interpolations, .. } => {
                        for ie in interpolations {
                            expr_reads(ie, &mut dialogue_rw);
                        }
                    }
                    DialogueInstr::Set { var_id, expr, .. } => {
                        dialogue_rw.set(*var_id as u32);
                        expr_reads(expr, &mut dialogue_rw);
                    }
                    DialogueInstr::SetIndex {
                        var_id, key, expr, ..
                    } => {
                        dialogue_rw.set(*var_id as u32);
                        expr_reads(key, &mut dialogue_rw);
                        expr_reads(expr, &mut dialogue_rw);
                    }
                    DialogueInstr::JumpIfFalse { cond, .. }
                    | DialogueInstr::Assert(cond)
                    | DialogueInstr::Assume(cond) => expr_reads(cond, &mut dialogue_rw),
                    DialogueInstr::Choice { options } => {
                        for opt in options {
                            if let Some(c) = &opt.cond {
                                expr_reads(c, &mut dialogue_rw);
                            }
                        }
                    }
                    DialogueInstr::DoActionWith { args, .. } => {
                        for a in args {
                            expr_reads(a, &mut dialogue_rw);
                        }
                    }
                    DialogueInstr::Emit { args, .. } => {
                        for a in args {
                            if let jaquay_ir::IrEmitArg::Expr { expr, .. } = a {
                                expr_reads(expr, &mut dialogue_rw);
                            }
                        }
                    }
                    DialogueInstr::InlineCheck { check_id, .. } => {
                        let chk = &prog.inline_checks[*check_id as usize];
                        if let jaquay_ir::IrInlineCheckKind::White {
                            watermark,
                            reopen_triggers,
                        } = &chk.kind
                        {
                            expr_reads(watermark, &mut dialogue_rw);
                            for tr in reopen_triggers {
                                match tr {
                                    jaquay_ir::IrReopenTrigger::Bool(e)
                                    | jaquay_ir::IrReopenTrigger::Int(e) => {
                                        expr_reads(e, &mut dialogue_rw);
                                    }
                                }
                            }
                        }
                        for r in &chk.prob_rules {
                            expr_reads(&r.cond, &mut dialogue_rw);
                        }
                        for m in &chk.modifiers {
                            expr_reads(&m.cond, &mut dialogue_rw);
                        }
                    }
                    _ => {}
                }
            }
        }

        // 3. Collect all variables visible to any property (plus fairness action selectors)
        let mut visible_vars = BitSet256::EMPTY;
        let mut fair_selectors: Vec<&str> = Vec::new();
        for prop in &prog.properties {
            match prop {
                IrProperty::Invariant { expr, .. }
                | IrProperty::TransitionInvariant { expr, .. }
                | IrProperty::Reachable { expr, .. } => expr_reads(expr, &mut visible_vars),
                IrProperty::DeadlockFree { unless, .. } => {
                    if let Some(u) = unless {
                        expr_reads(u, &mut visible_vars);
                    }
                }
                IrProperty::MeaningfulChoice {
                    branch_a,
                    branch_b,
                    convergence,
                    observables,
                    ..
                } => {
                    expr_reads(branch_a, &mut visible_vars);
                    expr_reads(branch_b, &mut visible_vars);
                    expr_reads(convergence, &mut visible_vars);
                    for (o, _) in observables {
                        expr_reads(o, &mut visible_vars);
                    }
                }
                IrProperty::ReactionCoverage {
                    convergence,
                    observables,
                    ..
                } => {
                    expr_reads(convergence, &mut visible_vars);
                    for (o, _) in observables {
                        expr_reads(o, &mut visible_vars);
                    }
                }
                IrProperty::NoSoftlock { formula, .. } | IrProperty::Ctl { formula, .. } => {
                    ctl_reads(formula, &mut visible_vars);
                    if ctl_uses_next(formula) {
                        visible_vars = BitSet256::ALL;
                    }
                }
                IrProperty::Temporal { fairness, prop, .. } => {
                    for fc in fairness {
                        fair_selectors.push(fc.action_selector.as_str());
                    }
                    match prop {
                        IrLtlProp::Always(e) | IrLtlProp::Eventually(e) => {
                            expr_reads(e, &mut visible_vars);
                        }
                        IrLtlProp::LeadsTo(a, b)
                        | IrLtlProp::Until(a, b)
                        | IrLtlProp::WeakUntil(a, b) => {
                            expr_reads(a, &mut visible_vars);
                            expr_reads(b, &mut visible_vars);
                        }
                        IrLtlProp::Formula(f) => {
                            ltl_reads(f, &mut visible_vars);
                            if ltl_uses_next(f) {
                                visible_vars = BitSet256::ALL;
                            }
                        }
                    }
                }
                IrProperty::ProbMin { .. }
                | IrProperty::ProbMax { .. }
                | IrProperty::ChoiceImpact { .. }
                | IrProperty::FailsafeCompletable { .. }
                | IrProperty::MissableAfter { .. }
                | IrProperty::RestSafe { .. }
                | IrProperty::DeadlineFeasible { .. }
                | IrProperty::CoReachable { .. }
                | IrProperty::MutuallyExclusive { .. } => {
                    // Quantitative MDP/DTMC, failsafe, and missable-window properties depend on
                    // exact branching/transition structure; mark all variables visible to keep POR sound.
                    visible_vars = BitSet256::ALL;
                }
            }
        }

        // 4. Per-action read/write profiles
        let n = prog.actions.len();
        let mut action_writes = vec![BitSet256::EMPTY; n];
        let mut action_reads = vec![BitSet256::EMPTY; n];
        let mut action_special = vec![false; n];
        let mut action_branching = vec![false; n];

        for (i, act) in prog.actions.iter().enumerate() {
            action_writes[i] = act.modifies_mask;
            let mut r = BitSet256::EMPTY;
            for clause in &act.requires {
                expr_reads(&clause.expr, &mut r);
                if expr_reads_at(&clause.expr) {
                    r |= loc_mask;
                }
                if expr_uses_special(&clause.expr) {
                    action_special[i] = true;
                }
            }
            if let Some(ens) = &act.ensures {
                expr_reads(ens, &mut r);
                if expr_reads_at(ens) {
                    r |= loc_mask;
                }
                if expr_uses_special(ens) {
                    action_special[i] = true;
                }
            }
            stmts_reads_and_nondet(&act.body, &mut r, &mut action_branching[i]);
            if !act.params.is_empty() || act.outcome_enum.is_some() {
                action_branching[i] = true;
            }
            action_reads[i] = r;
        }

        // 5. Global C1 + C2 eligibility for singleton ample sets:
        //    An action `i` is eligible iff:
        //    - deterministic (not branching/parameterized/nondet/sample) and no special predicates
        //    - non-empty writes (no-op actions don't help)
        //    - invisible to all properties (`writes[i] & visible_vars == 0`) & not in fairness
        //    - disjoint from `nav_reads` and `loc_mask` (independent of all Move transitions)
        //    - disjoint from `dialogue_rw` (independent of all Dialogue transitions)
        //    - independent of every other action `j != i`:
        //        `writes[i] & (reads[j] | writes[j]) == 0` AND
        //        `writes[j] & (reads[i] | writes[i]) == 0`
        let mut action_ample_eligible = vec![false; n];
        let mut action_loc_frozen_eligible = vec![false; n];
        let loc_and_nav_mask = nav_reads | loc_mask;
        for i in 0..n {
            let act = &prog.actions[i];
            if action_branching[i] || action_special[i] || action_writes[i].is_empty() {
                continue;
            }
            if action_writes[i].intersects(visible_vars) {
                continue;
            }
            if fair_selectors
                .iter()
                .any(|sel| *sel == act.name || sel.starts_with(&format!("{}::", act.name)))
            {
                continue;
            }
            if (action_writes[i] | action_reads[i]).intersects(dialogue_rw) {
                continue;
            }
            let mut indep_all = true;
            for j in 0..n {
                if i == j {
                    continue;
                }
                if action_writes[i].intersects(action_reads[j] | action_writes[j])
                    || action_writes[j].intersects(action_reads[i] | action_writes[i])
                {
                    indep_all = false;
                    break;
                }
            }
            if !indep_all {
                continue;
            }
            if !(action_writes[i] | action_reads[i]).intersects(loc_and_nav_mask) {
                action_ample_eligible[i] = true;
            } else if !action_writes[i].intersects(loc_and_nav_mask)
                && !action_reads[i].intersects(nav_reads.diff(loc_mask))
            {
                // Reads `loc` (e.g. `at(Region)`), writes neither `loc` nor `nav_reads`:
                // sound C1 singleton whenever `loc` and `nav_reads` are frozen at state `s`.
                action_loc_frozen_eligible[i] = true;
            }
        }

        Self {
            action_writes,
            action_reads,
            action_ample_eligible,
            action_loc_frozen_eligible,
            loc_mask,
            loc_and_nav_mask,
        }
    }

    pub fn is_ample_candidate(&self, label: &TransitionLabel) -> bool {
        match label {
            TransitionLabel::Action {
                action_id,
                branch: None,
                args,
                picks,
            } if args.is_empty() && picks.is_empty() => {
                self.action_ample_eligible
                    .get(*action_id as usize)
                    .copied()
                    .unwrap_or(false)
            }
            _ => false,
        }
    }

    /// Sound state-local C1 check: accepts globally eligible actions OR `loc`-reading actions
    /// when `loc` and `nav_reads` are frozen across all currently enabled transitions at state `s`.
    pub fn is_ample_candidate_in_state(
        &self,
        label: &TransitionLabel,
        enabled_labels: &[&TransitionLabel],
    ) -> bool {
        if self.is_ample_candidate(label) {
            return true;
        }
        let TransitionLabel::Action {
            action_id,
            branch: None,
            args,
            picks,
        } = label
        else {
            return false;
        };
        if !args.is_empty() || !picks.is_empty() {
            return false;
        }
        if !self
            .action_loc_frozen_eligible
            .get(*action_id as usize)
            .copied()
            .unwrap_or(false)
        {
            return false;
        }
        // Verify no enabled transition can move `loc` in this state (invisible action `i` writes
        // exclusively private variables unread by any property/nav/dialogue/other action, so
        // executing `i` first cannot disable any other transition and leads to a bisimilar state).
        for other in enabled_labels {
            match other {
                TransitionLabel::Move { .. } => return false,
                TransitionLabel::Action {
                    action_id: other_id,
                    ..
                } => {
                    if let Some(&w) = self.action_writes.get(*other_id as usize)
                        && w.intersects(self.loc_mask)
                    {
                        return false;
                    }
                }
                _ => return false,
            }
        }
        true
    }
}
