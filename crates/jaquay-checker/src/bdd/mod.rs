//! Pure-Rust zero-dependency Reduced Ordered Binary Decision Diagram (ROBBD) symbolic model
//! checker for JaquayScript.
//!
//! Encodes finite-state `CompiledProgram` models (`bool`, `int[lo..hi]`, `region`,
//! `enum`, `symmetric enum`, `set<E>`, `map<K, V>`, `navmap` moves/guards, parameterized actions,
//! `nondet`, `match outcome`, `choose`, `sample` without replacement, `requires`/`ensures`/
//! `modifies`/`assert`/`assume`, and full Yarn dialogues with `<<detour>>`, `<<once>>`,
//! `visited`/`visit_count`, inline skill checks, and `decreases:` checks) using interleaved
//! `(curr, next)` variable ordering and disjunctively partitioned transition relations.
//!
//! Fail-closed honesty:
//! - Properties outside the exact ROBBD domain (e.g., non-`always` LTL fairness properties) emit
//!   `Verdict::UnsupportedInSymbolic`, and unsupported model features return
//!   `Err(SymbolicError::Unsupported(...))` instead of silently approximating transitions.
//! - Exceeding `SymbolicConfig::max_bdd_nodes` returns `Err(SymbolicError::NodeLimitExceeded)`.
//! - Every extracted counterexample or reachability witness is decoded into a concrete trace and
//!   verified via `jaquay_ir::replay_trace` (`trace_replayed == true`).

use crate::{ConvergenceAudit, PropertyReport, Verdict};
use jaquay_ir::{
    CompiledProgram, IrCtlFormula, IrExpr, IrLtlProp, IrProperty, eval_expr, step_all_enabled,
};
use serde::{Deserialize, Serialize};
mod build;
pub(crate) mod bv;
mod ctl;
mod dialogue;
mod dialogue_state;
mod eval;
mod exec;
pub(crate) mod layout;
mod manager;
pub(crate) mod model;
mod queries;

pub use manager::BddManager;

pub(crate) use model::SymbolicModel;
use model::*;
pub(crate) use queries::project_reachable_tuples_symbolic;
use queries::{check_symbolic_meaningful_choice, check_symbolic_reaction_coverage};
use std::collections::HashSet;

pub type Bdd = u32;
pub const FALSE: Bdd = 0;
pub const TRUE: Bdd = 1;

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct SymbolicConfig {
    /// Fail-closed cap on total unique ROBBD nodes allocated.
    pub max_bdd_nodes: usize,
    /// Maximum bit width allowed for a single `int[lo..hi]` state variable (default: 16).
    pub max_int_bits: u32,
}

impl Default for SymbolicConfig {
    fn default() -> Self {
        Self {
            max_bdd_nodes: 500_000,
            max_int_bits: 16,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SymbolicError {
    /// Program uses a feature outside the exact ROBBD encoder's scope (fail closed).
    Unsupported(String),
    /// ROBBD manager hit `max_bdd_nodes` before completing verification (fail closed).
    NodeLimitExceeded { limit: usize },
}

impl std::fmt::Display for SymbolicError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SymbolicError::Unsupported(reason) => write!(f, "symbolic backend unsupported: {reason}"),
            SymbolicError::NodeLimitExceeded { limit } => {
                write!(f, "symbolic backend hit BDD node limit ({limit} nodes)")
            }
        }
    }
}

impl std::error::Error for SymbolicError {}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SymbolicReport {
    pub backend: String,
    pub state_bits: usize,
    /// Exact count for up to $2^{53}$ states (IEEE-754 f64 approximation above that).
    pub reachable_states_approx: f64,
    /// Exact count when reachable states fit in `u128`.
    pub reachable_states_exact: Option<u128>,
    pub reachability_diameter: usize,
    pub bdd_nodes_allocated: usize,
    pub transition_partitions: usize,
    pub assumptions: Vec<String>,
    pub runtime_errors: Vec<PropertyReport>,
    pub properties: Vec<PropertyReport>,
    pub overall_pass: bool,
    /// Declared reaction `match` arms (`table :: pattern`) unreachable in the symbolic state space.
    #[serde(default)]
    pub unreachable_match_arms: Vec<String>,
    /// Declared companion interjection hooks (`Node :: Actor`) unreachable in the symbolic state space.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unreachable_interjections: Vec<String>,
    /// Per-convergence-event braided outcome audits (`meaningful_choice` / `reaction_coverage`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub convergence_audits: Vec<ConvergenceAudit>,
}


/// Runs exact symbolic ROBBD verification on `prog` without recursive `failsafe_completable`
/// orchestration (used directly by adversarial/phase sub-checks).
pub(crate) fn check_program_symbolic_core(
    prog: &CompiledProgram,
    cfg: SymbolicConfig,
) -> Result<SymbolicReport, SymbolicError> {
    check_program_symbolic_with(prog, cfg, |spec| PropertyReport {
        name: spec.name.clone(),
        kind: "failsafe_completable".into(),
        verdict: Verdict::UnsupportedInSymbolic,
        detail: "recursive failsafe_completable is not supported inside sub-checks".into(),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: false,
    })
}

/// Runs exact symbolic ROBBD verification on `prog`, delegating `failsafe_completable` properties
/// to `check_failsafe`.
pub(crate) fn check_program_symbolic_with<F>(
    prog: &CompiledProgram,
    cfg: SymbolicConfig,
    check_failsafe: F,
) -> Result<SymbolicReport, SymbolicError>
where
    F: Fn(&crate::shared::FailsafeSpec) -> PropertyReport,
{
    let mut model = SymbolicModel::build(prog, cfg)?;
    let (reached, layers) = model.compute_reachable()?;
    let has_succ = {
        let pre_r = model.pre_image(reached)?;
        model.mgr.and(reached, pre_r)?
    };
    let (reachable_states_approx, reachable_states_exact) =
        model.mgr.sat_count_curr(reached, model.num_state_bits);

    // 1. Check runtime contract / bounds / assert / div-by-zero errors
    let mut runtime_errors = Vec::new();
    let reached_err = model.mgr.and(reached, model.error_bdd)?;
    if reached_err != FALSE {
        let (root_opt, st_opt, mut labels) = model.extract_trace_to(&layers, reached_err)?;
        let mut detail = "symbolic runtime contract/bounds violation detected".to_string();
        if let Some(st) = st_opt
            && let Some(step) = step_all_enabled(prog, &st)
                .into_iter()
                .find(|s| s.violation.is_some())
        {
            detail = format!("runtime contract/bounds violation: {:?}", step.violation.unwrap());
            labels.push(step.label);
        }
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, true);
        runtime_errors.push(PropertyReport {
            name: "RuntimeContracts".into(),
            kind: "contract".into(),
            verdict: Verdict::Fail,
            detail,
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        });
    }

    // 1b. Post-reachability zero-state-cost symbolic audit of `ambient` read-only nodes.
    let ambient_err = model.verify_ambient_nodes_symbolic(reached)?;
    if ambient_err != FALSE && runtime_errors.is_empty() {
        let (root_opt, st_opt, mut labels) = model.extract_trace_to(&layers, ambient_err)?;
        let mut detail =
            "symbolic runtime contract/bounds violation detected in ambient dialogue".to_string();
        if let Some(st) = st_opt
            && let Some((amb_labels, viol)) = crate::find_concrete_ambient_violation(prog, &st)
        {
            detail = format!("runtime contract/bounds violation in ambient dialogue: {viol:?}");
            labels.extend(amb_labels);
        }
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, true);
        runtime_errors.push(PropertyReport {
            name: "RuntimeContracts".into(),
            kind: "contract".into(),
            verdict: Verdict::Fail,
            detail,
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        });
    }

    // 2. Check all declared properties symbolically
    let mut properties = Vec::new();
    let mut convergence_audits = Vec::new();
    for prop in &prog.properties {
        let report = match prop {
            IrProperty::Invariant { name, expr } => {
                check_symbolic_invariant(&mut model, reached, &layers, name, "invariant", expr)?
            }
            IrProperty::Temporal {
                name,
                fairness,
                prop: IrLtlProp::Always(expr),
            } if fairness.is_empty() => {
                check_symbolic_invariant(&mut model, reached, &layers, name, "temporal", expr)?
            }
            IrProperty::TransitionInvariant { name, expr } => {
                check_symbolic_transition_invariant(&mut model, reached, &layers, name, expr)?
            }
            IrProperty::DeadlockFree { name, unless } => {
                let no_succ = model.mgr.not(has_succ)?;
                let mut dead = model.mgr.and(reached, no_succ)?;
                if let Some(u) = unless {
                    let ub = model.eval_state_pred(u)?;
                    let nub = model.mgr.not(ub)?;
                    dead = model.mgr.and(dead, nub)?;
                }
                if dead != FALSE {
                    let (root_opt, st_opt, labels) = model.extract_trace_to(&layers, dead)?;
                    let (trace, replayed) =
                        model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
                    let st_desc = st_opt
                        .map(|s| prog.format_state(&s))
                        .unwrap_or_else(|| "<state>".into());
                    PropertyReport {
                        name: name.clone(),
                        kind: "deadlock_free".into(),
                        verdict: Verdict::Fail,
                        detail: format!(
                            "deadlock (0 enabled transitions) in non-terminal state ({st_desc})"
                        ),
                        trace,
                        cycle: Vec::new(),
                        trace_replayed: replayed,
                    }
                } else {
                    PropertyReport {
                        name: name.clone(),
                        kind: "deadlock_free".into(),
                        verdict: Verdict::Pass,
                        detail: "all non-terminal states have at least one enabled transition (symbolic ROBBD)".into(),
                        trace: Vec::new(),
                        cycle: Vec::new(),
                        trace_replayed: true,
                    }
                }
            }
            IrProperty::Reachable { name, expr } => {
                let p = model.eval_state_pred(expr)?;
                let hit = model.mgr.and(reached, p)?;
                if hit != FALSE {
                    let (root_opt, _, labels) = model.extract_trace_to(&layers, hit)?;
                    let (trace, replayed) =
                        model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
                    PropertyReport {
                        name: name.clone(),
                        kind: "reachable".into(),
                        verdict: Verdict::Pass,
                        detail: format!("symbolic witness found in {} step(s)", labels.len()),
                        trace,
                        cycle: Vec::new(),
                        trace_replayed: replayed,
                    }
                } else {
                    PropertyReport {
                        name: name.clone(),
                        kind: "reachable".into(),
                        verdict: Verdict::Fail,
                        detail: "target predicate is UNREACHABLE across the entire symbolic state space".into(),
                        trace: Vec::new(),
                        cycle: Vec::new(),
                        trace_replayed: true,
                    }
                }
            }
            IrProperty::NoSoftlock { name, formula } => {
                check_symbolic_ctl(
                    &mut model,
                    reached,
                    has_succ,
                    &layers,
                    name,
                    "no_softlock",
                    formula,
                )?
            }
            IrProperty::Ctl { name, formula } => {
                check_symbolic_ctl(&mut model, reached, has_succ, &layers, name, "ctl", formula)?
            }
            IrProperty::Temporal { name, .. } => PropertyReport {
                name: name.clone(),
                kind: "temporal".into(),
                verdict: Verdict::UnsupportedInSymbolic,
                detail: format!(
                    "temporal LTL/fairness property '{name}' is outside ROBBD scope; verify via explicit checker (`jaquay check`) or NuXmv (`jaquay export --format smv`)"
                ),
                trace: Vec::new(),
                cycle: Vec::new(),
                trace_replayed: false,
            },
            IrProperty::MeaningfulChoice {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                strict,
            } => {
                let (rep, audit) = check_symbolic_meaningful_choice(
                    &mut model,
                    reached,
                    &layers,
                    name,
                    branch_a,
                    branch_b,
                    convergence,
                    observables,
                    *strict,
                )?;
                convergence_audits.push(audit);
                rep
            }
            IrProperty::ReactionCoverage {
                name,
                convergence,
                observables,
                min_distinct,
            } => {
                let (rep, audit) = check_symbolic_reaction_coverage(
                    &mut model,
                    reached,
                    &layers,
                    name,
                    convergence,
                    observables,
                    *min_distinct,
                )?;
                convergence_audits.push(audit);
                rep
            }
            IrProperty::ProbMin { name, .. }
            | IrProperty::ProbMax { name, .. }
            | IrProperty::ChoiceImpact { name, .. } => {
                let kind = match prop {
                    IrProperty::ProbMin { .. } => "prob_min",
                    IrProperty::ProbMax { .. } => "prob_max",
                    _ => "choice_impact",
                };
                PropertyReport {
                    name: name.clone(),
                    kind: kind.into(),
                    verdict: Verdict::UnsupportedInSymbolic,
                    detail: format!(
                        "probabilistic property '{name}' requires quantitative MDP/DTMC analysis; verify via explicit checker (`jaquay check`) or `jaquay stats`"
                    ),
                    trace: Vec::new(),
                    cycle: Vec::new(),
                    trace_replayed: false,
                }
            }
            IrProperty::FailsafeCompletable {
                name,
                goal,
                unless,
                actors,
                adversary_statuses,
                strike,
                max_kills,
            } => {
                let spec = crate::shared::FailsafeSpec {
                    name: name.clone(),
                    goal: goal.clone(),
                    unless: unless.clone(),
                    actors: actors.clone(),
                    adversary_statuses: adversary_statuses.clone(),
                    strike: *strike,
                    max_kills: *max_kills,
                    synthesized_from_no_softlock: false,
                };
                check_failsafe(&spec)
            }
            IrProperty::MissableAfter {
                name,
                after,
                target,
                already_satisfied,
                unless,
                strict_closure,
                ..
            } => {
                let formulas = crate::shared::build_missable_ctl_formulas(
                    after,
                    target,
                    already_satisfied,
                    unless.as_ref(),
                );
                let pre_rep = check_symbolic_ctl(
                    &mut model,
                    reached,
                    has_succ,
                    &layers,
                    name,
                    "missable_after",
                    &formulas.pre_reachable,
                )?;
                if pre_rep.verdict != Verdict::Pass {
                    PropertyReport {
                        name: name.clone(),
                        kind: "missable_after".into(),
                        verdict: pre_rep.verdict,
                        detail: "vacuous missable_after: target is never reachable before the lockout condition holds".into(),
                        trace: pre_rep.trace,
                        cycle: Vec::new(),
                        trace_replayed: pre_rep.trace_replayed,
                    }
                } else {
                    let lock_rep = check_symbolic_ctl(
                        &mut model,
                        reached,
                        has_succ,
                        &layers,
                        name,
                        "missable_after",
                        &formulas.no_pre_lockout,
                    )?;
                    if lock_rep.verdict != Verdict::Pass {
                        PropertyReport {
                            name: name.clone(),
                            kind: "missable_after".into(),
                            verdict: lock_rep.verdict,
                            detail: format!(
                                "accidental pre-window lockout: target became permanently unreachable before the declared lockout condition (trace replayed: {})",
                                lock_rep.trace_replayed
                            ),
                            trace: lock_rep.trace,
                            cycle: Vec::new(),
                            trace_replayed: lock_rep.trace_replayed,
                        }
                    } else {
                        let close_rep = check_symbolic_ctl(
                            &mut model,
                            reached,
                            has_succ,
                            &layers,
                            name,
                            "missable_after",
                            &formulas.cleanly_closed,
                        )?;
                        crate::shared::combine_missable_closure(name, *strict_closure, close_rep)
                    }
                }
            }
            IrProperty::RestSafe {
                name,
                formula,
                ..
            } => check_symbolic_ctl(
                &mut model,
                reached,
                has_succ,
                &layers,
                name,
                "rest_safe",
                formula,
            )?,
            IrProperty::DeadlineFeasible {
                name,
                clock_id,
                before_deadline_target,
                ..
            } => {
                let pred_bdd = model.eval_state_pred(before_deadline_target)?;
                let hit = model.mgr.and(reached, pred_bdd)?;
                let clk = &prog.clocks[*clock_id as usize];
                if hit != FALSE {
                    let (root_opt, _, labels) = model.extract_trace_to(&layers, hit)?;
                    let (trace, replayed) =
                        model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
                    PropertyReport {
                        name: name.clone(),
                        kind: "deadline_feasible".into(),
                        verdict: Verdict::Pass,
                        detail: format!(
                            "reachable before clock '{}' deadline (symbolic ROBBD)",
                            clk.name
                        ),
                        trace,
                        cycle: Vec::new(),
                        trace_replayed: replayed,
                    }
                } else {
                    PropertyReport {
                        name: name.clone(),
                        kind: "deadline_feasible".into(),
                        verdict: Verdict::Fail,
                        detail: format!(
                            "target is NEVER reachable before clock '{}' hard deadline (symbolic ROBBD)",
                            clk.name
                        ),
                        trace: Vec::new(),
                        cycle: Vec::new(),
                        trace_replayed: false,
                    }
                }
            }
            IrProperty::CoReachable { name, formula, .. } => {
                let sat = model.eval_ctl(formula, reached, has_succ)?;
                let good_init = model.mgr.and(model.init, sat)?;
                if good_init != FALSE {
                    PropertyReport {
                        name: name.clone(),
                        kind: "co_reachable".into(),
                        verdict: Verdict::Pass,
                        detail: "co-reachable in a single playthrough (symbolic ROBBD)".into(),
                        trace: Vec::new(),
                        cycle: Vec::new(),
                        trace_replayed: true,
                    }
                } else {
                    PropertyReport {
                        name: name.clone(),
                        kind: "co_reachable".into(),
                        verdict: Verdict::Fail,
                        detail: "MUTUAL EXCLUSIVITY CONFLICT: predicates are NEVER co-reachable in any single playthrough (symbolic ROBBD)".into(),
                        trace: Vec::new(),
                        cycle: Vec::new(),
                        trace_replayed: false,
                    }
                }
            }
            IrProperty::MutuallyExclusive { name, formula, .. } => check_symbolic_ctl(
                &mut model,
                reached,
                has_succ,
                &layers,
                name,
                "mutually_exclusive",
                formula,
            )?,
        };
        properties.push(report);
    }

    let overall_pass = runtime_errors.is_empty()
        && properties.iter().all(|p| p.verdict == Verdict::Pass);

    let mut unreachable_match_arms = Vec::new();
    for table in &prog.reaction_tables {
        for (arm_idx, arm) in table.arms.iter().enumerate() {
            let guard = model.match_arm_guards[table.id as usize][arm_idx];
            if model.mgr.and(reached, guard)? == FALSE {
                unreachable_match_arms.push(format!("{} :: {}", table.name, arm.pattern_label));
            }
        }
    }
    let mut unreachable_interjections = Vec::new();
    for ij in &prog.interjections {
        let guard = model.interjection_guards[ij.id as usize];
        if model.mgr.and(reached, guard)? == FALSE {
            let node_title = &prog.nodes[ij.node_id as usize].title;
            let actor_name = &prog.actors[ij.actor_id as usize].name;
            let label = match &ij.slot {
                Some(s) => format!("{node_title} :: {actor_name}@{s}"),
                None => format!("{node_title} :: {actor_name}"),
            };
            unreachable_interjections.push(label);
        }
    }

    Ok(SymbolicReport {
        backend: "robbd".into(),
        state_bits: model.num_state_bits,
        reachable_states_approx,
        reachable_states_exact,
        reachability_diameter: layers.len().saturating_sub(1),
        bdd_nodes_allocated: model.mgr.node_count(),
        transition_partitions: model.partitions.len(),
        assumptions: prog.assumptions.clone(),
        runtime_errors,
        properties,
        overall_pass,
        unreachable_match_arms,
        unreachable_interjections,
        convergence_audits,
    })
}


fn check_symbolic_invariant(
    model: &mut SymbolicModel<'_>,
    reached: Bdd,
    layers: &[Bdd],
    name: &str,
    kind: &str,
    expr: &IrExpr,
) -> Result<PropertyReport, SymbolicError> {
    let p = model.eval_state_pred(expr)?;
    let np = model.mgr.not(p)?;
    let bad = model.mgr.and(reached, np)?;
    if bad != FALSE {
        let (root_opt, st_opt, labels) = model.extract_trace_to(layers, bad)?;
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
        let st_desc = st_opt
            .map(|s| model.prog.format_state(&s))
            .unwrap_or_else(|| "<state>".into());
        return Ok(PropertyReport {
            name: name.into(),
            kind: kind.into(),
            verdict: Verdict::Fail,
            detail: format!("invariant violated in reachable state ({st_desc})"),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        });
    }
    Ok(PropertyReport {
        name: name.into(),
        kind: kind.into(),
        verdict: Verdict::Pass,
        detail: "held across all reachable states (symbolic ROBBD)".into(),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    })
}

fn check_symbolic_transition_invariant(
    model: &mut SymbolicModel<'_>,
    reached: Bdd,
    layers: &[Bdd],
    name: &str,
    expr: &IrExpr,
) -> Result<PropertyReport, SymbolicError> {
    let curr = model.curr_state_sym_vars()?;
    let next = model.next_state_sym_vars()?;
    let mut err = FALSE;
    let pred_rel = model.eval_bool_expr(expr, &curr, Some(&next), &curr, &[], &[], TRUE, &mut err)?;
    let npred = model.mgr.not(pred_rel)?;

    let mut primed = HashSet::new();
    collect_primed_vars(expr, &mut primed);

    for i in 0..model.partitions.len() {
        let mut rel = model.mgr.and(reached, model.partitions[i].rel)?;
        // Add frame identity `x'_v == x_v` for primed variables read by `expr` that aren't in `mod_vars`.
        for &vid in &primed {
            if !model.partitions[i].mod_vars.contains(&vid) {
                let slot = model.slots[vid as usize].clone();
                let eq = model.encode_slot_next_eq(&slot, &curr[vid as usize])?;
                rel = model.mgr.and(rel, eq)?;
            }
        }
        let bad = model.mgr.and(rel, npred)?;
        if bad != FALSE {
            let pair = model.decode_pre_post_from_bdd(bad, &model.partitions[i]);
            let mut labels = Vec::new();
            let mut root_opt = None;
            let mut detail = "transition invariant violated (symbolic ROBBD)".to_string();
            if let Some((pre_st, post_st)) = pair {
                let pre_bdd = model.encode_concrete_state(&pre_st)?;
                let (r_opt, _, mut stem) = model.extract_trace_to(layers, pre_bdd)?;
                root_opt = r_opt;
                if let Some(step) = step_all_enabled(model.prog, &pre_st)
                    .into_iter()
                    .find(|s| s.violation.is_none() && s.next_state == post_st)
                {
                    detail = format!(
                        "transition invariant violated by '{}' ({}) -> ({})",
                        model.prog.format_label(&step.label),
                        model.prog.format_state(&pre_st),
                        model.prog.format_state(&post_st)
                    );
                    stem.push(step.label);
                }
                labels = stem;
            }
            let (trace, replayed) =
                model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
            return Ok(PropertyReport {
                name: name.into(),
                kind: "transition_invariant".into(),
                verdict: Verdict::Fail,
                detail,
                trace,
                cycle: Vec::new(),
                trace_replayed: replayed,
            });
        }
    }
    Ok(PropertyReport {
        name: name.into(),
        kind: "transition_invariant".into(),
        verdict: Verdict::Pass,
        detail: "held across all reachable transitions (symbolic ROBBD)".into(),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    })
}

fn check_symbolic_ctl(
    model: &mut SymbolicModel<'_>,
    reached: Bdd,
    has_succ: Bdd,
    layers: &[Bdd],
    name: &str,
    kind: &str,
    formula: &IrCtlFormula,
) -> Result<PropertyReport, SymbolicError> {
    let sat = model.eval_ctl(formula, reached, has_succ)?;
    let nsat = model.mgr.not(sat)?;
    let bad_init = model.mgr.and(model.init, nsat)?;
    if bad_init != FALSE {
        let bad_target = if let IrCtlFormula::AG(inner) = formula {
            let inner_sat = model.eval_ctl(inner, reached, has_succ)?;
            let n_inner = model.mgr.not(inner_sat)?;
            let bad = model.mgr.and(reached, n_inner)?;
            if bad != FALSE { bad } else { bad_init }
        } else {
            bad_init
        };
        let (root_opt, st_opt, labels) = model.extract_trace_to(layers, bad_target)?;
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
        let st_desc = st_opt
            .map(|s| model.prog.format_state(&s))
            .unwrap_or_else(|| "<init>".into());
        let msg = if kind == "no_softlock" {
            format!("SOFTLOCK DETECTED at state ({st_desc}) — no valid path to goal remains!")
        } else {
            format!("CTL property failed at state ({st_desc})")
        };
        return Ok(PropertyReport {
            name: name.into(),
            kind: kind.into(),
            verdict: Verdict::Fail,
            detail: msg,
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        });
    }
    Ok(PropertyReport {
        name: name.into(),
        kind: kind.into(),
        verdict: Verdict::Pass,
        detail: "verified across all reachable states (symbolic ROBBD)".into(),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    })
}

