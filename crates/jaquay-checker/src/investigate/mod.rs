//! Failure-forward richness & Rule-of-Three investigation-redundancy audit (`jaquay investigate`,
//! Issue #34).
//!
//! Pure post-IR analysis over `CompiledProgram` and its explicit `StateGraph`:
//! 1. **Failure-forward richness classifier:** Audits every `<<white_check>>`, `<<red_check>>`,
//!    `<<check>>`, and `host action` failure outcome branch as `Substantive`, `PureStall`,
//!    `TerminalUncaught`, or `Unreachable`, with kernel-replayed witness traces.
//! 2. **Non-terminal death/respawn safety audit:** Tracks revival/death counter progression and
//!    downstream threshold readers, verifying that post-respawn states remain inside `EF(goal)`
//!    and outside any inescapable respawn-only cycle.
//! 3. **Epistemic clue-chain & orphan-clue audit:** Flags discovery/clue booleans and `set<Enum>`
//!    items written on reachable transitions that have zero downstream mechanical or narrative
//!    readers (excluding pure auxiliary one-shot side-guards on multi-variable actions).
//! 4. **Rule-of-Three gate redundancy audit:** Counts **reachable** independent unlock pathways
//!    (distinct entry routes + live `||` guard disjuncts, ignoring dead/unsatisfiable disjuncts)
//!    for guarded NavMap regions and audited goals/milestones against `--min-paths <K>`.
//! 5. **Premature-consumption trap detection:** Flags irrecoverable loss of a clue/key item that
//!    permanently locks out a downstream reachable dialogue node, choice, navmap edge, action,
//!    or target.

use crate::clocks::{depth_from_root, eval_bool_cached, reconstruct_verified_trace};
use crate::economy::{
    backward_ef, expr_mentions_bool_positively, expr_mentions_set_member_positively,
    reconstruct_transition_trace, system_var_ids,
};
use crate::shared::extract_no_softlock_goal;
use crate::{CheckOptions, NavCache, StateGraph, TraceStep};
use jaquay_ir::{
    BinaryOp, BitSet256, CompiledProgram, DialogueInstr, EmittedEffect, IrActionStmt, IrCtlFormula,
    IrEmitArg, IrExpr, IrInlineCheckKind, IrLtlFormula, IrLtlProp, IrProperty, IrReopenTrigger,
    IrType, TransitionLabel, Value, WorldState, expr_uses_nav, render_expr, step_all_enabled,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashSet, VecDeque};

mod clues;
mod failure;

use clues::{audit_gate_redundancy, audit_orphan_clues, audit_premature_consumptions};
use failure::{audit_failure_forward, audit_respawn};

const MAX_DNF_DISJUNCTS: usize = 32;

#[derive(Debug, Clone, Copy)]
pub struct InvestigateConfig {
    pub max_states: usize,
    pub min_paths: usize,
}

impl Default for InvestigateConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            min_paths: 2,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct InvestigateOverrides {
    /// Explicit clue variable names (`--clues`).
    pub clues: Option<Vec<String>>,
    /// Explicit respawn/revival counter integer variable name (`--respawn-var`).
    pub respawn_var: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FailureClass {
    /// Mutates world state, opens an alternate branch/scene, or emits a distinct consequence.
    Substantive,
    /// Zero world-state mutation, no alternate branch/scene, and no distinct host consequence.
    PureStall,
    /// Drops out of `EF(main_goal)` or lands in an unannounced dead-end state without warning/rescue.
    TerminalUncaught,
    /// Fail arm never executed on any reachable state.
    Unreachable,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FailureForwardAudit {
    pub source_kind: String,
    pub name: String,
    pub location: String,
    pub classification: FailureClass,
    pub reachable_fail_transitions: usize,
    pub mutates_world_state: bool,
    pub opens_alternate_branch: bool,
    pub emits_distinct_consequence: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RespawnAudit {
    pub transitions: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub counter_var: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub min_counter: Option<i64>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_counter: Option<i64>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub downstream_readers: Vec<String>,
    pub inescapable_loop: bool,
    pub locks_out_main_goal: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrphanClueFinding {
    pub clue: String,
    pub writers: Vec<String>,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GateRedundancyAudit {
    pub gate: String,
    pub gate_kind: String,
    pub independent_paths: usize,
    pub min_required: usize,
    pub below_threshold: bool,
    pub live_pathways: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub dead_disjuncts: Vec<String>,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PrematureConsumptionFinding {
    pub item: String,
    pub transition: String,
    pub lost_consumers: Vec<String>,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InvestigateReport {
    pub states_explored: usize,
    pub truncated: bool,
    pub min_paths: usize,
    pub failure_checks: Vec<FailureForwardAudit>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub respawn_audit: Option<RespawnAudit>,
    pub orphan_clues: Vec<OrphanClueFinding>,
    pub gate_redundancy: Vec<GateRedundancyAudit>,
    pub premature_consumptions: Vec<PrematureConsumptionFinding>,
    pub overall_pass: bool,
}

#[derive(Debug, Clone)]
pub(super) struct AuditedGoal {
    pub(super) name: String,
    pub(super) expr: IrExpr,
    pub(super) unless: Option<IrExpr>,
    pub(super) is_main_goal: bool,
}

pub(super) fn is_failure_branch_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    [
        "fail", "miss", "loss", "lost", "defeat", "retreat", "flee", "die", "dead", "death",
        "botch", "fumble", "blunder", "caught", "abort", "collapse",
    ]
    .iter()
    .any(|kw| lower.contains(kw))
}

pub(super) fn is_respawn_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    [
        "death", "died", "die", "respawn", "revive", "revival", "slab", "defeat", "faint",
        "knockout",
    ]
    .iter()
    .any(|kw| lower.contains(kw))
}

pub(super) fn is_clue_like_name(name: &str) -> bool {
    let lower = name.to_ascii_lowercase();
    [
        "clue", "fact", "evidence", "lead", "dossier", "hint", "note", "proof", "witness",
        "secret", "intel", "testimony", "rumor", "rumour", "receipt", "ledger", "key", "code",
        "cipher", "memor", "discover", "found_", "knows_", "learned_", "inspected_",
    ]
    .iter()
    .any(|kw| lower.contains(kw))
}

pub(super) fn collect_goals(prog: &CompiledProgram) -> Vec<AuditedGoal> {
    let mut goals = Vec::new();
    for prop in &prog.properties {
        match prop {
            IrProperty::NoSoftlock { name, formula } => {
                if let Some((goal, unless)) = extract_no_softlock_goal(formula) {
                    goals.push(AuditedGoal {
                        name: format!("no_softlock:{name}"),
                        expr: goal,
                        unless,
                        is_main_goal: true,
                    });
                }
            }
            IrProperty::Reachable { name, expr } => {
                goals.push(AuditedGoal {
                    name: format!("reachable:{name}"),
                    expr: expr.clone(),
                    unless: None,
                    is_main_goal: false,
                });
            }
            _ => {}
        }
    }
    if goals.is_empty() {
        for tag in &prog.tags {
            goals.push(AuditedGoal {
                name: tag.name.clone(),
                expr: tag.expr.clone(),
                unless: None,
                is_main_goal: false,
            });
        }
    }
    goals
}

pub(super) fn collect_ctl_read_vars(f: &IrCtlFormula, out: &mut BitSet256) {
    match f {
        IrCtlFormula::Atom(e) => *out |= e.read_var_mask(),
        IrCtlFormula::Not(a)
        | IrCtlFormula::EX(a)
        | IrCtlFormula::AX(a)
        | IrCtlFormula::EF(a)
        | IrCtlFormula::AF(a)
        | IrCtlFormula::EG(a)
        | IrCtlFormula::AG(a) => collect_ctl_read_vars(a, out),
        IrCtlFormula::And(a, b)
        | IrCtlFormula::Or(a, b)
        | IrCtlFormula::Implies(a, b)
        | IrCtlFormula::EU(a, b)
        | IrCtlFormula::AU(a, b)
        | IrCtlFormula::EW(a, b)
        | IrCtlFormula::AW(a, b)
        | IrCtlFormula::ER(a, b)
        | IrCtlFormula::AR(a, b) => {
            collect_ctl_read_vars(a, out);
            collect_ctl_read_vars(b, out);
        }
    }
}

pub(super) fn collect_ltl_read_vars(f: &IrLtlFormula, out: &mut BitSet256) {
    match f {
        IrLtlFormula::Atom(e) => *out |= e.read_var_mask(),
        IrLtlFormula::Not(a)
        | IrLtlFormula::Next(a)
        | IrLtlFormula::Always(a)
        | IrLtlFormula::Eventually(a) => collect_ltl_read_vars(a, out),
        IrLtlFormula::And(a, b)
        | IrLtlFormula::Or(a, b)
        | IrLtlFormula::Implies(a, b)
        | IrLtlFormula::Iff(a, b)
        | IrLtlFormula::Until(a, b)
        | IrLtlFormula::WeakUntil(a, b)
        | IrLtlFormula::Release(a, b)
        | IrLtlFormula::LeadsTo(a, b) => {
            collect_ltl_read_vars(a, out);
            collect_ltl_read_vars(b, out);
        }
    }
}

pub(super) fn collect_ltl_prop_read_vars(p: &IrLtlProp, out: &mut BitSet256) {
    match p {
        IrLtlProp::Always(e) | IrLtlProp::Eventually(e) => *out |= e.read_var_mask(),
        IrLtlProp::LeadsTo(a, b) | IrLtlProp::Until(a, b) | IrLtlProp::WeakUntil(a, b) => {
            *out |= a.read_var_mask();
            *out |= b.read_var_mask();
        }
        IrLtlProp::Formula(f) => collect_ltl_read_vars(f, out),
    }
}

pub(super) fn collect_emit_args_read_vars(args: &[IrEmitArg], out: &mut BitSet256) {
    for a in args {
        if let IrEmitArg::Expr { expr, .. } = a {
            *out |= expr.read_var_mask();
        }
    }
}

pub(super) fn collect_action_stmt_reads(stmts: &[IrActionStmt], out: &mut BitSet256) {
    for stmt in stmts {
        match stmt {
            IrActionStmt::Assign { expr, .. } => *out |= expr.read_var_mask(),
            IrActionStmt::AssignIndex { key, expr, .. } => {
                *out |= key.read_var_mask();
                *out |= expr.read_var_mask();
            }
            IrActionStmt::If {
                cond,
                then_body,
                else_body,
            } => {
                *out |= cond.read_var_mask();
                collect_action_stmt_reads(then_body, out);
                collect_action_stmt_reads(else_body, out);
            }
            IrActionStmt::Choose {
                cond,
                body,
                else_body,
                ..
            } => {
                if let Some(c) = cond {
                    *out |= c.read_var_mask();
                }
                collect_action_stmt_reads(body, out);
                if let Some(eb) = else_body {
                    collect_action_stmt_reads(eb, out);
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
                    *out |= c.read_var_mask();
                }
                collect_action_stmt_reads(body, out);
                if let Some(eb) = else_body {
                    collect_action_stmt_reads(eb, out);
                }
            }
            IrActionStmt::Nondet { branches } | IrActionStmt::MatchOutcome { arms: branches } => {
                for (_, body) in branches {
                    collect_action_stmt_reads(body, out);
                }
            }
            IrActionStmt::Emit { args, .. } => collect_emit_args_read_vars(args, out),
            IrActionStmt::Assert(e) | IrActionStmt::Assume(e) => *out |= e.read_var_mask(),
            IrActionStmt::RecordMatchArm { .. } | IrActionStmt::UncoveredMatch { .. } => {}
        }
    }
}

pub(super) fn collect_action_stmt_writes(stmts: &[IrActionStmt], out: &mut BTreeSet<u16>) {
    for stmt in stmts {
        match stmt {
            IrActionStmt::Assign { var_id, .. } | IrActionStmt::AssignIndex { var_id, .. } => {
                out.insert(*var_id);
            }
            IrActionStmt::Sample {
                pool_var_id,
                body,
                else_body,
                ..
            } => {
                out.insert(*pool_var_id);
                collect_action_stmt_writes(body, out);
                if let Some(eb) = else_body {
                    collect_action_stmt_writes(eb, out);
                }
            }
            IrActionStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_action_stmt_writes(then_body, out);
                collect_action_stmt_writes(else_body, out);
            }
            IrActionStmt::Choose {
                body, else_body, ..
            } => {
                collect_action_stmt_writes(body, out);
                if let Some(eb) = else_body {
                    collect_action_stmt_writes(eb, out);
                }
            }
            IrActionStmt::Nondet { branches } | IrActionStmt::MatchOutcome { arms: branches } => {
                for (_, body) in branches {
                    collect_action_stmt_writes(body, out);
                }
            }
            IrActionStmt::Emit { .. }
            | IrActionStmt::Assert(_)
            | IrActionStmt::Assume(_)
            | IrActionStmt::RecordMatchArm { .. }
            | IrActionStmt::UncoveredMatch { .. } => {}
        }
    }
}

pub(super) fn collect_property_read_vars(prop: &IrProperty, out: &mut BitSet256) {
    match prop {
        IrProperty::Invariant { expr, .. }
        | IrProperty::TransitionInvariant { expr, .. }
        | IrProperty::Reachable { expr, .. } => *out |= expr.read_var_mask(),
        IrProperty::DeadlockFree { unless, .. } => {
            if let Some(u) = unless {
                *out |= u.read_var_mask();
            }
        }
        IrProperty::NoSoftlock { formula, .. }
        | IrProperty::Ctl { formula, .. }
        | IrProperty::RestSafe { formula, .. }
        | IrProperty::CoReachable { formula, .. }
        | IrProperty::MutuallyExclusive { formula, .. } => collect_ctl_read_vars(formula, out),
        IrProperty::Temporal { prop, .. } => collect_ltl_prop_read_vars(prop, out),
        IrProperty::MeaningfulChoice {
            branch_a,
            branch_b,
            convergence,
            observables,
            ..
        } => {
            *out |= branch_a.read_var_mask();
            *out |= branch_b.read_var_mask();
            *out |= convergence.read_var_mask();
            for (o, _) in observables {
                *out |= o.read_var_mask();
            }
        }
        IrProperty::ReactionCoverage {
            convergence,
            observables,
            ..
        } => {
            *out |= convergence.read_var_mask();
            for (o, _) in observables {
                *out |= o.read_var_mask();
            }
        }
        IrProperty::ProbMin { target, .. } | IrProperty::ProbMax { target, .. } => {
            *out |= target.read_var_mask();
        }
        IrProperty::ChoiceImpact {
            branch_a,
            branch_b,
            convergence,
            observables,
            ..
        } => {
            *out |= branch_a.read_var_mask();
            *out |= branch_b.read_var_mask();
            *out |= convergence.read_var_mask();
            for (o, _) in observables {
                *out |= o.read_var_mask();
            }
        }
        IrProperty::FailsafeCompletable { goal, unless, .. } => {
            *out |= goal.read_var_mask();
            if let Some(u) = unless {
                *out |= u.read_var_mask();
            }
        }
        IrProperty::MissableAfter {
            after,
            target,
            already_satisfied,
            unless,
            ..
        } => {
            *out |= after.read_var_mask();
            *out |= target.read_var_mask();
            *out |= already_satisfied.read_var_mask();
            if let Some(u) = unless {
                *out |= u.read_var_mask();
            }
        }
        IrProperty::DeadlineFeasible { target, .. } => *out |= target.read_var_mask(),
    }
}

pub(super) fn label_outcomes(lbl: &TransitionLabel) -> &[String] {
    match lbl {
        TransitionLabel::EnterDialogue { outcomes, .. }
        | TransitionLabel::ChooseDialogue { outcomes, .. } => outcomes,
        _ => &[],
    }
}

pub(super) fn effects_for_step(
    prog: &CompiledProgram,
    st: &WorldState,
    lbl: &TransitionLabel,
) -> Vec<EmittedEffect> {
    step_all_enabled(prog, st)
        .into_iter()
        .find(|s| &s.label == lbl)
        .map(|s| s.emitted_effects)
        .unwrap_or_default()
}

pub(super) fn fail_arm_jumps_or_pauses_statically(prog: &CompiledProgram, node_id: u16, fail_pc: u16) -> bool {
    let instrs = &prog.nodes[node_id as usize].instrs;
    let mut visited = vec![false; instrs.len()];
    let mut stack = vec![fail_pc as usize];
    while let Some(pc) = stack.pop() {
        if pc >= instrs.len() || visited[pc] {
            continue;
        }
        visited[pc] = true;
        match &instrs[pc] {
            DialogueInstr::JumpNode(target) if *target != node_id => return true,
            DialogueInstr::DetourNode { .. } | DialogueInstr::Choice { .. } => return true,
            DialogueInstr::JumpNode(_) | DialogueInstr::Return | DialogueInstr::Stop => {}
            DialogueInstr::Goto(t) => stack.push(*t as usize),
            DialogueInstr::JumpIfFalse { target_pc, .. } => {
                stack.push(pc + 1);
                stack.push(*target_pc as usize);
            }
            DialogueInstr::GuardOnce { skip_pc, .. } => {
                stack.push(pc + 1);
                stack.push(*skip_pc as usize);
            }
            DialogueInstr::NondetBranch { targets } => {
                for (_, t) in targets {
                    stack.push(*t as usize);
                }
            }
            DialogueInstr::InlineCheck {
                pass_pc, fail_pc, ..
            } => {
                stack.push(*pass_pc as usize);
                stack.push(*fail_pc as usize);
            }
            _ => stack.push(pc + 1),
        }
    }
    false
}

/// Runs the complete `jaquay investigate` audit over `prog`.
pub fn audit_investigate(
    prog: &CompiledProgram,
    cfg: InvestigateConfig,
    overrides: &InvestigateOverrides,
) -> Result<InvestigateReport, String> {
    if cfg.min_paths == 0 {
        return Err("min_paths must be >= 1".into());
    }

    // Validate overrides early before exploring.
    let explicit_clue_ids: Option<BTreeSet<u16>> = if let Some(names) = &overrides.clues {
        let mut set = BTreeSet::new();
        for name in names {
            let Some(v) = prog.vars.iter().find(|v| v.name == *name) else {
                return Err(format!("unknown clue variable '{name}'"));
            };
            if !matches!(v.ty, IrType::Bool | IrType::Set(_)) {
                return Err(format!(
                    "clue variable '{name}' must have type `bool` or `set<Enum>`"
                ));
            }
            set.insert(v.id);
        }
        Some(set)
    } else {
        None
    };

    let explicit_respawn_var: Option<u16> = if let Some(name) = &overrides.respawn_var {
        let Some(v) = prog.vars.iter().find(|v| v.name == *name) else {
            return Err(format!("unknown respawn variable '{name}'"));
        };
        if !matches!(v.ty, IrType::IntRange { .. }) {
            return Err(format!(
                "respawn variable '{name}' must be a bounded integer (`int[lo..hi]`)"
            ));
        }
        Some(v.id)
    } else {
        None
    };

    let opts = CheckOptions {
        max_states: cfg.max_states,
        ..CheckOptions::default()
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    let n = graph.states.len();

    if graph.truncated {
        return Ok(InvestigateReport {
            states_explored: n,
            truncated: true,
            min_paths: cfg.min_paths,
            failure_checks: Vec::new(),
            respawn_audit: None,
            orphan_clues: Vec::new(),
            gate_redundancy: Vec::new(),
            premature_consumptions: Vec::new(),
            overall_pass: false,
        });
    }

    let sys_vars = system_var_ids(prog);
    let goals = collect_goals(prog);
    let mut nav_cache = NavCache::new(n, prog.regions.len());

    let mut goal_hits: Vec<Vec<bool>> = Vec::with_capacity(goals.len());
    let mut goal_unless_hits: Vec<Vec<bool>> = Vec::with_capacity(goals.len());
    let mut goal_can_reach: Vec<Vec<bool>> = Vec::with_capacity(goals.len());
    let mut goal_root_reachable: Vec<bool> = Vec::with_capacity(goals.len());

    for g in &goals {
        let uses_nav_g = expr_uses_nav(&g.expr);
        let mut hit = vec![false; n];
        for (sid, slot) in hit.iter_mut().enumerate().take(n) {
            *slot = eval_bool_cached(prog, &graph, sid, &g.expr, uses_nav_g, &mut nav_cache);
        }
        let unless_hit = if let Some(u_expr) = &g.unless {
            let uses_nav_u = expr_uses_nav(u_expr);
            let mut uh = vec![false; n];
            for (sid, slot) in uh.iter_mut().enumerate().take(n) {
                *slot = eval_bool_cached(prog, &graph, sid, u_expr, uses_nav_u, &mut nav_cache);
            }
            uh
        } else {
            vec![false; n]
        };
        let ef = backward_ef(&graph, &hit);
        let root_ok = (0..graph.num_roots).any(|r| ef[r]);
        goal_hits.push(hit);
        goal_unless_hits.push(unless_hit);
        goal_can_reach.push(ef);
        goal_root_reachable.push(root_ok);
    }

    // ── Pillar 1: Failure-forward richness classifier ─────────────────────────────
    let failure_checks = audit_failure_forward(
        prog,
        &graph,
        &goals,
        &goal_hits,
        &goal_unless_hits,
        &goal_can_reach,
    );

    // ── Pillar 2: Non-terminal death/respawn safety audit ─────────────────────────
    let respawn_audit = audit_respawn(
        prog,
        &graph,
        &sys_vars,
        explicit_respawn_var,
        &goals,
        &goal_hits,
        &goal_unless_hits,
        &goal_can_reach,
    );

    // ── Pillar 3: Epistemic clue-chain & orphan-clue audit ────────────────────────
    let orphan_clues = audit_orphan_clues(prog, &graph, &sys_vars, explicit_clue_ids.as_ref());

    // ── Pillar 4: Rule-of-Three gate redundancy audit ─────────────────────────────
    let gate_redundancy = audit_gate_redundancy(
        prog,
        &graph,
        cfg.min_paths,
        &goals,
        &goal_hits,
        &goal_root_reachable,
        &mut nav_cache,
    );

    // ── Pillar 5: Premature-consumption trap detection ────────────────────────────
    let premature_consumptions = audit_premature_consumptions(
        prog,
        &graph,
        &sys_vars,
        &goals,
        &goal_hits,
        &goal_can_reach,
    );

    let has_bad_failure = failure_checks.iter().any(|f| {
        matches!(
            f.classification,
            FailureClass::PureStall | FailureClass::TerminalUncaught
        )
    });
    let has_bad_respawn = respawn_audit
        .as_ref()
        .is_some_and(|r| r.inescapable_loop || r.locks_out_main_goal);
    let has_bottleneck = gate_redundancy.iter().any(|g| g.below_threshold);

    let overall_pass = !has_bad_failure
        && !has_bad_respawn
        && orphan_clues.is_empty()
        && !has_bottleneck
        && premature_consumptions.is_empty();

    Ok(InvestigateReport {
        states_explored: n,
        truncated: false,
        min_paths: cfg.min_paths,
        failure_checks,
        respawn_audit,
        orphan_clues,
        gate_redundancy,
        premature_consumptions,
        overall_pass,
    })
}
