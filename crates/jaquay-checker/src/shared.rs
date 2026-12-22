//! Shared pure analysis helpers used across symbolic, explicit, probabilistic, and audit passes.

use crate::{PropertyReport, StateGraph, TraceStep, Verdict};
use jaquay_ir::{
    BitSet256, CompiledProgram, DialogueInstr, EvalCtx, FailsafeKillBudget, FailsafeStrikeMode,
    IrAction, IrActionStmt, IrCtlFormula, IrEmitArg, IrExpr, IrInlineCheckKind, IrReactionTable,
    Value, WorldState, eval_bool, eval_expr,
};
use jaquay_lang::{AssignOp, UnaryOp};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeSet, VecDeque};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MatrixEntry {
    /// Formatted values corresponding to `ReactionMatrixReport::vars`.
    pub tuple: Vec<String>,
    /// Shortest witness playtrace reaching a state with this combination.
    pub trace: Vec<TraceStep>,
    /// Hard-Core Invariant: verified via `jaquay_ir::replay_trace`.
    pub trace_replayed: bool,
}

/// Extracted specification of a failsafe audit (either from an explicit `failsafe_completable`
/// property or synthesized from a `no_softlock` property under `--audit-failsafes`).
#[derive(Debug, Clone)]
pub struct FailsafeSpec {
    pub name: String,
    pub goal: IrExpr,
    pub unless: Option<IrExpr>,
    pub actors: Vec<u16>,
    pub adversary_statuses: Vec<u16>,
    pub strike: FailsafeStrikeMode,
    pub max_kills: FailsafeKillBudget,
    /// True if synthesized automatically by `--audit-failsafes` from a `no_softlock` property.
    pub synthesized_from_no_softlock: bool,
}

/// Extracts `(goal, unless)` from a `no_softlock` CTL formula of shape `AG (!ended => EF goal)` or
/// `AG (EF goal)` so `--audit-failsafes` can automatically audit existing specs without requiring
/// a duplicate `failsafe_completable` declaration.
pub fn extract_no_softlock_goal(formula: &IrCtlFormula) -> Option<(IrExpr, Option<IrExpr>)> {
    let IrCtlFormula::AG(inner) = formula else {
        return None;
    };
    match inner.as_ref() {
        IrCtlFormula::EF(g) => match g.as_ref() {
            IrCtlFormula::Atom(goal) => Some((goal.clone(), None)),
            _ => None,
        },
        IrCtlFormula::Implies(lhs, rhs) => {
            let IrCtlFormula::EF(g) = rhs.as_ref() else {
                return None;
            };
            let IrCtlFormula::Atom(goal) = g.as_ref() else {
                return None;
            };
            let unless = match lhs.as_ref() {
                IrCtlFormula::Not(u) => match u.as_ref() {
                    IrCtlFormula::Atom(u_expr) => Some(u_expr.clone()),
                    _ => None,
                },
                IrCtlFormula::Atom(cond) => {
                    Some(IrExpr::Unary(UnaryOp::Not, Box::new(cond.clone())))
                }
                _ => return None,
            };
            Some((goal.clone(), unless))
        }
        _ => None,
    }
}

/// The 3 canonical CTL formulas defining `missable_after(after) target [unless]`.
pub struct MissableCtlFormulas {
    /// Non-vacuity: `EF (!after && target)`.
    pub pre_reachable: IrCtlFormula,
    /// Pre-window accidental-lockout guard: `AG ((!after && !already_satisfied && !unless) => EF target)`.
    pub no_pre_lockout: IrCtlFormula,
    /// Post-window closure check: `AG (after => !target)`.
    pub cleanly_closed: IrCtlFormula,
}

/// Builds the 3 canonical CTL formulas for a `missable_after` contract (shared identically by
/// explicit BFS and `--symbolic` ROBBD).
pub fn build_missable_ctl_formulas(
    after: &IrExpr,
    target: &IrExpr,
    already_satisfied: &IrExpr,
    unless: Option<&IrExpr>,
) -> MissableCtlFormulas {
    let not_after = IrCtlFormula::Not(Box::new(IrCtlFormula::Atom(after.clone())));
    let target_atom = IrCtlFormula::Atom(target.clone());
    let pre_reachable = IrCtlFormula::EF(Box::new(IrCtlFormula::And(
        Box::new(not_after.clone()),
        Box::new(target_atom.clone()),
    )));

    let not_done = IrCtlFormula::Not(Box::new(IrCtlFormula::Atom(already_satisfied.clone())));
    let mut pre = IrCtlFormula::And(Box::new(not_after), Box::new(not_done));
    if let Some(u) = unless {
        pre = IrCtlFormula::And(
            Box::new(pre),
            Box::new(IrCtlFormula::Not(Box::new(IrCtlFormula::Atom(u.clone())))),
        );
    }
    let no_pre_lockout = IrCtlFormula::AG(Box::new(IrCtlFormula::Implies(
        Box::new(pre),
        Box::new(IrCtlFormula::EF(Box::new(target_atom.clone()))),
    )));

    let cleanly_closed = IrCtlFormula::AG(Box::new(IrCtlFormula::Implies(
        Box::new(IrCtlFormula::Atom(after.clone())),
        Box::new(IrCtlFormula::Not(Box::new(target_atom))),
    )));

    MissableCtlFormulas {
        pre_reachable,
        no_pre_lockout,
        cleanly_closed,
    }
}

/// Shared closure result combiner used by both explicit and symbolic `missable_after` checkers.
pub(crate) fn combine_missable_closure(
    name: &str,
    strict_closure: bool,
    close_rep: PropertyReport,
) -> PropertyReport {
    match close_rep.verdict {
        Verdict::Pass => PropertyReport {
            name: name.to_string(),
            kind: "missable_after".to_string(),
            verdict: Verdict::Pass,
            detail: "reachable before lockout, zero accidental pre-window lockouts, and cleanly closed afterward".into(),
            trace: Vec::new(),
            cycle: Vec::new(),
            trace_replayed: false,
        },
        Verdict::Fail if strict_closure => PropertyReport {
            name: name.to_string(),
            kind: "missable_after".to_string(),
            verdict: Verdict::Fail,
            detail: format!(
                "strict missable_after closure violated: target remains accessible after lockout condition holds (trace replayed: {})",
                close_rep.trace_replayed
            ),
            trace: close_rep.trace,
            cycle: Vec::new(),
            trace_replayed: close_rep.trace_replayed,
        },
        Verdict::Fail => PropertyReport {
            name: name.to_string(),
            kind: "missable_after".to_string(),
            verdict: Verdict::Pass,
            detail: "reachable before lockout with zero accidental pre-window lockouts (advisory: still accessible in some post-lockout states)".into(),
            trace: Vec::new(),
            cycle: Vec::new(),
            trace_replayed: false,
        },
        other => PropertyReport {
            name: name.to_string(),
            kind: "missable_after".to_string(),
            verdict: other,
            detail: close_rep.detail,
            trace: close_rep.trace,
            cycle: Vec::new(),
            trace_replayed: close_rep.trace_replayed,
        },
    }
}

// ---------------------------------------------------------------------------
// 1. Sound Static Read-Mask Collection (Invariant B1)
// ---------------------------------------------------------------------------

fn collect_emit_args_reads(args: &[IrEmitArg], out: &mut BitSet256) {
    for arg in args {
        if let IrEmitArg::Expr { expr, .. } = arg {
            *out = out.union(expr.read_var_mask());
        }
    }
}

fn collect_action_stmts_reads(stmts: &[IrActionStmt], out: &mut BitSet256) {
    for stmt in stmts {
        match stmt {
            IrActionStmt::Assign { var_id, op, expr } => {
                *out = out.union(expr.read_var_mask());
                if *op != AssignOp::Assign {
                    out.set(*var_id as u32);
                }
            }
            IrActionStmt::AssignIndex {
                var_id,
                key,
                op,
                expr,
            } => {
                *out = out.union(key.read_var_mask());
                *out = out.union(expr.read_var_mask());
                if *op != AssignOp::Assign {
                    out.set(*var_id as u32);
                }
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                *out = out.union(cond.read_var_mask());
                collect_action_stmts_reads(then_body, out);
                collect_action_stmts_reads(else_body, out);
            }
            IrActionStmt::Choose {
                cond,
                body,
                else_body,
                ..
            } => {
                if let Some(c) = cond {
                    *out = out.union(c.read_var_mask());
                }
                collect_action_stmts_reads(body, out);
                if let Some(eb) = else_body {
                    collect_action_stmts_reads(eb, out);
                }
            }
            IrActionStmt::Sample {
                pool_var_id,
                cond,
                body,
                else_body,
                ..
            } => {
                out.set(*pool_var_id as u32);
                if let Some(c) = cond {
                    *out = out.union(c.read_var_mask());
                }
                collect_action_stmts_reads(body, out);
                if let Some(eb) = else_body {
                    collect_action_stmts_reads(eb, out);
                }
            }
            IrActionStmt::Nondet { branches } | IrActionStmt::MatchOutcome { arms: branches } => {
                for (_, body) in branches {
                    collect_action_stmts_reads(body, out);
                }
            }
            IrActionStmt::Emit { args, .. } => collect_emit_args_reads(args, out),
            IrActionStmt::Assert(e) | IrActionStmt::Assume(e) => {
                *out = out.union(e.read_var_mask());
            }
            IrActionStmt::RecordMatchArm { .. } | IrActionStmt::UncoveredMatch { .. } => {}
        }
    }
}

pub(crate) fn collect_action_reads(action: &IrAction, out: &mut BitSet256) {
    for req in &action.requires {
        *out = out.union(req.expr.read_var_mask());
    }
    if let Some(ens) = &action.ensures {
        *out = out.union(ens.read_var_mask());
    }
    collect_action_stmts_reads(&action.body, out);
}

fn collect_inline_check_reads(prog: &CompiledProgram, check_id: u16, out: &mut BitSet256) {
    if let Some(chk) = prog.inline_checks.get(check_id as usize) {
        if let IrInlineCheckKind::White {
            watermark,
            reopen_triggers,
        } = &chk.kind
        {
            *out = out.union(watermark.read_var_mask());
            for tr in reopen_triggers {
                match tr {
                    jaquay_ir::IrReopenTrigger::Bool(e) | jaquay_ir::IrReopenTrigger::Int(e) => {
                        *out = out.union(e.read_var_mask());
                    }
                }
            }
        }
        for r in &chk.prob_rules {
            *out = out.union(r.cond.read_var_mask());
        }
        for m in &chk.modifiers {
            *out = out.union(m.cond.read_var_mask());
        }
    }
}

/// Collects the sound static read-mask for dialogue node `start_nid` and all nodes transitively
/// reachable via `<<jump>>` / `<<detour>>` (plus any actions invoked via `<<do>>`).
pub(crate) fn collect_node_reads(prog: &CompiledProgram, start_nid: u16) -> BitSet256 {
    let mut out = BitSet256::EMPTY;
    let mut visited = vec![false; prog.nodes.len()];
    let mut queue = VecDeque::new();
    if (start_nid as usize) < prog.nodes.len() {
        visited[start_nid as usize] = true;
        queue.push_back(start_nid);
    }

    while let Some(nid) = queue.pop_front() {
        let node = &prog.nodes[nid as usize];
        for req in &node.requires {
            out = out.union(req.expr.read_var_mask());
        }
        if let Some(ens) = &node.ensures {
            out = out.union(ens.read_var_mask());
        }
        if let Some(dec) = &node.decreases {
            out = out.union(dec.read_var_mask());
        }
        for instr in &node.instrs {
            match instr {
                DialogueInstr::Line { interpolations, .. } => {
                    for e in interpolations {
                        out = out.union(e.read_var_mask());
                    }
                }
                DialogueInstr::Set { var_id, op, expr } => {
                    out = out.union(expr.read_var_mask());
                    if *op != AssignOp::Assign {
                        out.set(*var_id as u32);
                    }
                }
                DialogueInstr::SetIndex {
                    var_id,
                    key,
                    op,
                    expr,
                } => {
                    out = out.union(key.read_var_mask());
                    out = out.union(expr.read_var_mask());
                    if *op != AssignOp::Assign {
                        out.set(*var_id as u32);
                    }
                }
                DialogueInstr::JumpIfFalse { cond, .. } => {
                    out = out.union(cond.read_var_mask());
                }
                DialogueInstr::JumpNode(t) | DialogueInstr::DetourNode { target_node: t, .. } => {
                    if (*t as usize) < prog.nodes.len() && !visited[*t as usize] {
                        visited[*t as usize] = true;
                        queue.push_back(*t);
                    }
                }
                DialogueInstr::DoAction(aid) => {
                    if let Some(act) = prog.actions.get(*aid as usize) {
                        collect_action_reads(act, &mut out);
                    }
                }
                DialogueInstr::DoActionWith { action_id, args } => {
                    for a in args {
                        out = out.union(a.read_var_mask());
                    }
                    if let Some(act) = prog.actions.get(*action_id as usize) {
                        collect_action_reads(act, &mut out);
                    }
                }
                DialogueInstr::Emit { args, .. } => collect_emit_args_reads(args, &mut out),
                DialogueInstr::Assert(e) | DialogueInstr::Assume(e) => {
                    out = out.union(e.read_var_mask());
                }
                DialogueInstr::Choice { options } => {
                    for opt in options {
                        if let Some(c) = &opt.cond {
                            out = out.union(c.read_var_mask());
                        }
                        if let Some(cid) = opt.check_id {
                            collect_inline_check_reads(prog, cid, &mut out);
                        }
                    }
                }
                DialogueInstr::InlineCheck { check_id, .. } => {
                    collect_inline_check_reads(prog, *check_id, &mut out);
                }
                DialogueInstr::Goto(_)
                | DialogueInstr::Return
                | DialogueInstr::Stop
                | DialogueInstr::NondetBranch { .. }
                | DialogueInstr::RecordMatchArm { .. }
                | DialogueInstr::UncoveredMatch { .. }
                | DialogueInstr::RecordInterjection { .. }
                | DialogueInstr::RecordPassiveCheck { .. }
                | DialogueInstr::GuardOnce { .. } => {}
            }
        }
    }
    out
}

// ---------------------------------------------------------------------------
// 3. Table Ownership, Arm Classification, Entropy & Skeletons
// ---------------------------------------------------------------------------

fn action_stmts_contain_table(stmts: &[IrActionStmt], table_id: u16) -> bool {
    for stmt in stmts {
        match stmt {
            IrActionStmt::RecordMatchArm { table_id: tid, .. }
            | IrActionStmt::UncoveredMatch { table_id: tid }
                if *tid == table_id =>
            {
                return true;
            }
            IrActionStmt::If {
                then_body,
                else_body,
                ..
            } => {
                if action_stmts_contain_table(then_body, table_id)
                    || action_stmts_contain_table(else_body, table_id)
                {
                    return true;
                }
            }
            IrActionStmt::Choose {
                body, else_body, ..
            }
            | IrActionStmt::Sample {
                body, else_body, ..
            } => {
                if action_stmts_contain_table(body, table_id)
                    || else_body
                        .as_deref()
                        .is_some_and(|eb| action_stmts_contain_table(eb, table_id))
                {
                    return true;
                }
            }
            IrActionStmt::Nondet { branches } | IrActionStmt::MatchOutcome { arms: branches }
                if branches
                    .iter()
                    .any(|(_, b)| action_stmts_contain_table(b, table_id))
                => {
                    return true;
                }
            _ => {}
        }
    }
    false
}

pub(crate) fn find_owning_action_id(prog: &CompiledProgram, table: &IrReactionTable) -> Option<u16> {
    if table.node_id.is_some() {
        return None;
    }
    for act in &prog.actions {
        if action_stmts_contain_table(&act.body, table.id) {
            return Some(act.id);
        }
    }
    // Fallback for default-only 0-arm action match tables where neither RecordMatchArm nor
    // UncoveredMatch was emitted.
    for act in &prog.actions {
        if table.name == format!("action '{}'", act.name) {
            return Some(act.id);
        }
    }
    None
}

/// Determines which dialogue transitions inside `node` (`EnterDialogue` vs specific `ChooseDialogue`
/// options) can execute `table_id` without crossing another `Choice` boundary.
pub(crate) fn dialogue_table_trigger_points(
    prog: &CompiledProgram,
    node_id: u16,
    table_id: u16,
) -> (bool, BTreeSet<u16>) {
    let node = &prog.nodes[node_id as usize];
    let reaches_from = |start_pc: u16| -> bool {
        let mut seen = vec![false; node.instrs.len()];
        let mut q = VecDeque::new();
        if (start_pc as usize) < node.instrs.len() {
            seen[start_pc as usize] = true;
            q.push_back(start_pc as usize);
        }
        while let Some(pc) = q.pop_front() {
            match &node.instrs[pc] {
                DialogueInstr::RecordMatchArm { table_id: tid, .. }
                | DialogueInstr::UncoveredMatch { table_id: tid }
                    if *tid == table_id =>
                {
                    return true;
                }
                DialogueInstr::Choice { .. }
                | DialogueInstr::Stop
                | DialogueInstr::Return
                | DialogueInstr::JumpNode(_) => {}
                DialogueInstr::Goto(t) => {
                    let t = *t as usize;
                    if t < node.instrs.len() && !seen[t] {
                        seen[t] = true;
                        q.push_back(t);
                    }
                }
                DialogueInstr::JumpIfFalse { target_pc, .. } => {
                    for nxt in [pc + 1, *target_pc as usize] {
                        if nxt < node.instrs.len() && !seen[nxt] {
                            seen[nxt] = true;
                            q.push_back(nxt);
                        }
                    }
                }
                DialogueInstr::InlineCheck {
                    pass_pc, fail_pc, ..
                } => {
                    for nxt in [*pass_pc as usize, *fail_pc as usize] {
                        if nxt < node.instrs.len() && !seen[nxt] {
                            seen[nxt] = true;
                            q.push_back(nxt);
                        }
                    }
                }
                DialogueInstr::NondetBranch { targets } => {
                    for &(_, t) in targets {
                        let t = t as usize;
                        if t < node.instrs.len() && !seen[t] {
                            seen[t] = true;
                            q.push_back(t);
                        }
                    }
                }
                _ => {
                    let nxt = pc + 1;
                    if nxt < node.instrs.len() && !seen[nxt] {
                        seen[nxt] = true;
                        q.push_back(nxt);
                    }
                }
            }
        }
        false
    };

    let mut on_enter = reaches_from(0);
    let mut on_choices = BTreeSet::new();
    for instr in &node.instrs {
        if let DialogueInstr::Choice { options } = instr {
            for (idx, opt) in options.iter().enumerate() {
                if reaches_from(opt.target_pc) {
                    on_choices.insert(idx as u16);
                }
            }
        }
    }
    // Fallback for default-only 0-arm tables (no RecordMatchArm / UncoveredMatch emitted).
    if !on_enter && on_choices.is_empty() {
        on_enter = true;
    }
    (on_enter, on_choices)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ArmOutcome {
    Specialized(usize),
    PartialWildcard(usize),
    FullWildcard(usize),
    Default,
    Uncovered,
}

pub(crate) fn classify_tuple_outcome(table: &IrReactionTable, raw_vals: &[Value]) -> ArmOutcome {
    for (idx, arm) in table.arms.iter().enumerate() {
        let matched = arm
            .values
            .iter()
            .zip(raw_vals.iter())
            .all(|(pat, v)| pat.is_none_or(|p| p == *v));
        if matched {
            let all_concrete = arm.values.iter().all(|v| v.is_some());
            let all_wildcard = arm.values.iter().all(|v| v.is_none());
            return if all_concrete {
                ArmOutcome::Specialized(idx)
            } else if all_wildcard {
                ArmOutcome::FullWildcard(idx)
            } else {
                ArmOutcome::PartialWildcard(idx)
            };
        }
    }
    if table.has_default {
        ArmOutcome::Default
    } else {
        ArmOutcome::Uncovered
    }
}

pub(crate) fn eval_table_tuple(
    prog: &CompiledProgram,
    st: &WorldState,
    table: &IrReactionTable,
) -> Option<(Vec<Value>, Vec<String>)> {
    let ctx = EvalCtx::new(prog, st);
    let mut raw = Vec::with_capacity(table.scrutinees.len());
    let mut fmt = Vec::with_capacity(table.scrutinees.len());
    for (expr, ty) in table.scrutinees.iter().zip(table.scrutinee_types.iter()) {
        let v = eval_expr(expr, ctx).ok()?;
        fmt.push(prog.format_value(ty, v));
        raw.push(v);
    }
    Some((raw, fmt))
}

pub(crate) fn verify_witness(
    prog: &CompiledProgram,
    graph: &StateGraph,
    sid: usize,
) -> (Vec<TraceStep>, bool) {
    let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sid);
    graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false)
}

pub(crate) fn ambient_node_matches_state(prog: &CompiledProgram, node_id: u16, st: &WorldState) -> bool {
    if st.dialogue.is_some() {
        return false;
    }
    let node = &prog.nodes[node_id as usize];
    if let Some(loc) = node.location
        && jaquay_ir::current_region(prog, st) != Some(loc)
    {
        return false;
    }
    match node.requires_expr() {
        None => true,
        Some(req) => eval_bool(&req, EvalCtx::new(prog, st)).unwrap_or(false),
    }
}

