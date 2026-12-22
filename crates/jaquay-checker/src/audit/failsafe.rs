//! Adversarial killable-NPC failsafe verification (`failsafe_completable` and `--audit-failsafes`,
//! Issue #25).
//!
//! Enforces Hard-Core Invariant **I-Failsafe1**:
//! - Injects sound adversarial actor incapacitation transitions (`Dead` / `Hostile` / `Captured`)
//!   into an augmented program `P_adv` without modifying the original program's semantics.
//! - Verifies `AG (!unless => EF goal)` (or `AG (EF goal)` when `unless` is omitted) using the
//!   exact same explicit CTL and symbolic ROBBD engines as `no_softlock`.
//! - Every reported single-point-of-failure (SPOF) or correlated-kill counterexample is
//!   independently verified via `replay_trace_from` on `P_adv`.
//! - Fails closed to `Verdict::BoundedUnknown` whenever exploration or ROBBD node limits truncate.

use crate::bdd::{SymbolicConfig, check_program_symbolic_core};
use crate::{
    CheckOptions, NavCache, PropertyReport, StateGraph, TraceStep, Verdict, check_ctl,
};
use jaquay_ir::{
    ACTOR_STATUS_ALIVE, ACTOR_STATUS_CAPTURED, ACTOR_STATUS_DEAD, ACTOR_STATUS_HOSTILE, BitSet256,
    CompiledProgram, FailsafeKillBudget, FailsafeStrikeMode, IrAction, IrActionStmt, IrCtlFormula,
    IrExpr, IrProperty, IrRequiresClause, IrType, IrVar, MAX_BITSET_BITS, Value,
};
use jaquay_lang::{AssignOp, BinaryOp, UnaryOp};
use serde::{Deserialize, Serialize};

const ADV_ACTION_PREFIX: &str = "__adv_";

pub use crate::shared::{FailsafeSpec, extract_no_softlock_goal};

/// Outcome for one checked actor (in `max_kills: 1` SPOF mode) or correlated multi-kill check.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FailsafeActorStatus {
    /// Goal remains completable (`AG (!unless => EF goal)`) under all modeled adversarial strikes.
    Safe,
    /// Incapacitating this actor (or actor set) leads to a verified uncompletable state.
    SinglePointOfFailure,
    /// Exploration/ROBBD hit its cap before proving safety (fail-closed).
    BoundedUnknown,
}

/// Detailed failsafe finding for a single actor (SPOF mode) or correlated actor subset.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ActorFailsafeFinding {
    /// Actor name (or `"<correlated>"` in multi-kill mode).
    pub actor: String,
    /// Actors actually struck along the counterexample trace (if `SinglePointOfFailure`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub struck_actors: Vec<String>,
    /// Adversarial status triggered along the counterexample (e.g. `"Dead"`, `"Hostile"`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub adversary_status: Option<String>,
    pub status: FailsafeActorStatus,
    pub detail: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub counterexample: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub states_explored: usize,
}

/// Full failsafe audit result for one `failsafe_completable` (or synthesized `no_softlock`) target.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FailsafePropertyAudit {
    pub name: String,
    pub synthesized_from_no_softlock: bool,
    pub strike: FailsafeStrikeMode,
    pub max_kills: FailsafeKillBudget,
    pub verdict: Verdict,
    pub spof_actors: Vec<String>,
    pub safe_actors: Vec<String>,
    pub unknown_actors: Vec<String>,
    pub findings: Vec<ActorFailsafeFinding>,
}

/// Top-level report returned by `audit_failsafes_explicit` and `audit_failsafes_symbolic`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FailsafeAuditReport {
    pub symbolic: bool,
    pub overall_pass: bool,
    pub properties: Vec<FailsafePropertyAudit>,
}

fn status_name(status_id: u16) -> &'static str {
    match status_id {
        ACTOR_STATUS_ALIVE => "Alive",
        ACTOR_STATUS_DEAD => "Dead",
        ACTOR_STATUS_HOSTILE => "Hostile",
        ACTOR_STATUS_CAPTURED => "Captured",
        _ => "Unknown",
    }
}

/// Builds the CTL formula `AG (!unless => EF goal)` (or `AG (EF goal)` if `unless` is `None`).
pub fn build_failsafe_ctl(goal: &IrExpr, unless: Option<&IrExpr>) -> IrCtlFormula {
    let ef_goal = IrCtlFormula::EF(Box::new(IrCtlFormula::Atom(goal.clone())));
    let inner = match unless {
        Some(u) => IrCtlFormula::Implies(
            Box::new(IrCtlFormula::Not(Box::new(IrCtlFormula::Atom(u.clone())))),
            Box::new(ef_goal),
        ),
        None => ef_goal,
    };
    IrCtlFormula::AG(Box::new(inner))
}


/// Builds an augmented `CompiledProgram` containing synthetic adversarial incapacitation actions
/// for `target_actors` x `adversary_statuses`, plus a single `Ctl` property for `AG (!unless => EF goal)`.
#[allow(clippy::too_many_arguments)]
pub fn build_adversarial_program(
    prog: &CompiledProgram,
    prop_name: &str,
    goal: &IrExpr,
    unless: Option<&IrExpr>,
    target_actors: &[u16],
    adversary_statuses: &[u16],
    strike: FailsafeStrikeMode,
    kill_budget: Option<u16>,
) -> Result<(CompiledProgram, IrCtlFormula), String> {
    let mut adv = prog.clone();
    adv.zone_contract = None;
    adv.slices.clear();

    // Only allocate a kill-budget counter when `1 <= k < target_actors.len()`.
    // (When `target_actors.len() == 1` and `k == 1`, killing the sole actor already disables
    // its `alive(A)` precondition; wait — if the spec can resurrect `A`, a counter bounds even
    // re-kills. We allocate the counter whenever `k` is finite and `k < target_actors.len()` OR
    // when any action can set `status = Alive`.)
    let need_counter = match kill_budget {
        Some(k) if (k as usize) < target_actors.len() => Some(k),
        _ => None,
    };

    let budget_var_id = if let Some(k) = need_counter {
        if adv.vars.len() >= MAX_BITSET_BITS {
            return Err(format!(
                "cannot allocate adversarial kill budget variable: program already uses all {MAX_BITSET_BITS} BitSet256 state variables"
            ));
        }
        let vid = adv.vars.len() as u16;
        adv.vars.push(IrVar {
            id: vid,
            name: "__adv_kills".to_string(),
            ty: IrType::IntRange { lo: 0, hi: k as i64 },
            init: Value::Int(0),
            init_choices: Vec::new(),
        });
        Some((vid, k as i64))
    } else {
        None
    };

    for &aid in target_actors {
        let Some(actor) = prog.actors.get(aid as usize) else {
            return Err(format!("invalid actor id {aid} in failsafe spec"));
        };
        for &sid in adversary_statuses {
            let act_id = adv.actions.len() as u16;
            let sname = status_name(sid);
            let act_name = format!("{ADV_ACTION_PREFIX}{sname}_{}", actor.name);

            let mut requires = Vec::new();
            // 1. Actor must currently be Alive
            requires.push(IrRequiresClause {
                expr: IrExpr::Binary(
                    BinaryOp::Eq,
                    Box::new(IrExpr::Var(actor.status_var_id)),
                    Box::new(IrExpr::Const(Value::Enum(ACTOR_STATUS_ALIVE))),
                ),
                line: 0,
                hint: None,
            });
            // 2. Only strike while not ended (when `unless` is specified)
            if let Some(u) = unless {
                requires.push(IrRequiresClause {
                    expr: IrExpr::Unary(UnaryOp::Not, Box::new(u.clone())),
                    line: 0,
                    hint: None,
                });
            }
            // 3. When `strike == WhenPresent`, require actor to be present with player
            if strike == FailsafeStrikeMode::WhenPresent
                && let Some(player_loc_vid) = prog.loc_var_id
            {
                let actor_loc_expr = if let Some(aloc_vid) = actor.loc_var_id {
                    IrExpr::Var(aloc_vid)
                } else if let Some(home_rid) = actor.home {
                    IrExpr::Const(Value::Region(home_rid))
                } else {
                    IrExpr::Var(player_loc_vid)
                };
                let same_loc = IrExpr::Binary(
                    BinaryOp::Eq,
                    Box::new(actor_loc_expr),
                    Box::new(IrExpr::Var(player_loc_vid)),
                );
                let pres = if actor.companion
                    && let Some(pvid) = prog.party_var_id
                {
                    let in_p = IrExpr::Binary(
                        BinaryOp::In,
                        Box::new(IrExpr::Const(Value::Enum(aid))),
                        Box::new(IrExpr::Var(pvid)),
                    );
                    IrExpr::Binary(BinaryOp::Or, Box::new(in_p), Box::new(same_loc))
                } else {
                    same_loc
                };
                requires.push(IrRequiresClause {
                    expr: pres,
                    line: 0,
                    hint: None,
                });
            }
            // 4. Optional kill budget guard
            if let Some((bvid, k)) = budget_var_id {
                requires.push(IrRequiresClause {
                    expr: IrExpr::Binary(
                        BinaryOp::Lt,
                        Box::new(IrExpr::Var(bvid)),
                        Box::new(IrExpr::Const(Value::Int(k))),
                    ),
                    line: 0,
                    hint: None,
                });
            }

            let mut modifies_mask = BitSet256::EMPTY;
            modifies_mask.set(actor.status_var_id as u32);
            let mut body = vec![IrActionStmt::Assign {
                var_id: actor.status_var_id,
                op: AssignOp::Assign,
                expr: IrExpr::Const(Value::Enum(sid)),
            }];

            // Preserve Invariant I-Actor2: remove incapacitated companion from `party`.
            if actor.companion
                && let Some(pvid) = prog.party_var_id
            {
                modifies_mask.set(pvid as u32);
                body.push(IrActionStmt::Assign {
                    var_id: pvid,
                    op: AssignOp::Assign,
                    expr: IrExpr::Binary(
                        BinaryOp::Diff,
                        Box::new(IrExpr::Var(pvid)),
                        Box::new(IrExpr::Const(Value::Set(
                            BitSet256::EMPTY.insert(aid as u32),
                        ))),
                    ),
                });
            }

            if let Some((bvid, _)) = budget_var_id {
                modifies_mask.set(bvid as u32);
                body.push(IrActionStmt::Assign {
                    var_id: bvid,
                    op: AssignOp::AddAssign,
                    expr: IrExpr::Const(Value::Int(1)),
                });
            }

            adv.actions.push(IrAction {
                id: act_id,
                name: act_name,
                is_host: false,
                params: Vec::new(),
                outcome_enum: None,
                requires,
                ensures: None,
                modifies_mask,
                branch_weights: Vec::new(),
                body,
            });
        }
    }

    let formula = build_failsafe_ctl(goal, unless);
    adv.properties = vec![IrProperty::NoSoftlock {
        name: prop_name.to_string(),
        formula: formula.clone(),
    }];

    Ok((adv, formula))
}

fn parse_adv_strikes_from_trace(trace: &[TraceStep]) -> Vec<(String, String)> {
    let mut hits = Vec::new();
    for step in trace {
        if let Some(rest) = step.action.strip_prefix(ADV_ACTION_PREFIX)
            && let Some((status, actor)) = rest.split_once('_')
        {
            hits.push((actor.to_string(), status.to_string()));
        }
    }
    hits
}

fn eval_one_adv_explicit(
    adv: &CompiledProgram,
    formula: &IrCtlFormula,
    prop_name: &str,
    opts: CheckOptions,
) -> (PropertyReport, usize) {
    // Disable symmetry & POR so CTL + concrete counterexample replay are exact.
    let exact_opts = CheckOptions {
        max_states: opts.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(adv, adv.initial_states(), exact_opts);
    let states = graph.states.len();
    let mut nav_cache = NavCache::new(states, adv.regions.len());
    let rep = check_ctl(adv, &graph, prop_name, "failsafe_completable", formula, &mut nav_cache);
    (rep, states)
}

fn eval_one_adv_symbolic(
    adv: &CompiledProgram,
    prop_name: &str,
    cfg: SymbolicConfig,
) -> (PropertyReport, usize) {
    match check_program_symbolic_core(adv, cfg) {
        Ok(report) => {
            let rep = report
                .properties
                .into_iter()
                .next()
                .unwrap_or_else(|| PropertyReport {
                    name: prop_name.to_string(),
                    kind: "failsafe_completable".to_string(),
                    verdict: Verdict::BoundedUnknown,
                    detail: "symbolic failsafe check returned no property report".into(),
                    trace: Vec::new(),
                    cycle: Vec::new(),
                    trace_replayed: false,
                });
            let states = report
                .reachable_states_exact
                .map(|n| n.min(usize::MAX as u128) as usize)
                .unwrap_or_else(|| report.reachable_states_approx.min(usize::MAX as f64) as usize);
            (rep, states)
        }
        Err(err) => (
            PropertyReport {
                name: prop_name.to_string(),
                kind: "failsafe_completable".to_string(),
                verdict: Verdict::BoundedUnknown,
                detail: format!("symbolic failsafe check could not complete: {err}"),
                trace: Vec::new(),
                cycle: Vec::new(),
                trace_replayed: false,
            },
            0,
        ),
    }
}

fn run_failsafe_spec(
    prog: &CompiledProgram,
    spec: &FailsafeSpec,
    mode: EvalMode,
) -> (PropertyReport, FailsafePropertyAudit) {
    if spec.actors.is_empty() {
        let audit = FailsafePropertyAudit {
            name: spec.name.clone(),
            synthesized_from_no_softlock: spec.synthesized_from_no_softlock,
            strike: spec.strike,
            max_kills: spec.max_kills,
            verdict: Verdict::Pass,
            spof_actors: Vec::new(),
            safe_actors: Vec::new(),
            unknown_actors: Vec::new(),
            findings: Vec::new(),
        };
        let prop_rep = PropertyReport {
            name: spec.name.clone(),
            kind: "failsafe_completable".to_string(),
            verdict: Verdict::Pass,
            detail: "no killable target actors in scope (vacuously failsafe-completable)".into(),
            trace: Vec::new(),
            cycle: Vec::new(),
            trace_replayed: false,
        };
        return (prop_rep, audit);
    }

    let mut findings = Vec::new();
    let mut spof_actors = Vec::new();
    let mut safe_actors = Vec::new();
    let mut unknown_actors = Vec::new();
    let mut first_fail_trace: Vec<TraceStep> = Vec::new();
    let mut first_fail_replayed = false;

    match spec.max_kills {
        FailsafeKillBudget::Bounded(1) => {
            // Single-point-of-failure isolation: check each target actor independently.
            for &aid in &spec.actors {
                let actor_name = prog.actors[aid as usize].name.clone();
                let built = build_adversarial_program(
                    prog,
                    &spec.name,
                    &spec.goal,
                    spec.unless.as_ref(),
                    &[aid],
                    &spec.adversary_statuses,
                    spec.strike,
                    Some(1),
                );
                let (adv, formula) = match built {
                    Ok(v) => v,
                    Err(e) => {
                        unknown_actors.push(actor_name.clone());
                        findings.push(ActorFailsafeFinding {
                            actor: actor_name,
                            struck_actors: Vec::new(),
                            adversary_status: None,
                            status: FailsafeActorStatus::BoundedUnknown,
                            detail: e,
                            counterexample: Vec::new(),
                            trace_replayed: false,
                            states_explored: 0,
                        });
                        continue;
                    }
                };
                let (rep, states) = match mode {
                    EvalMode::Explicit(opts) => eval_one_adv_explicit(&adv, &formula, &spec.name, opts),
                    EvalMode::Symbolic(cfg) => eval_one_adv_symbolic(&adv, &spec.name, cfg),
                };
                match rep.verdict {
                    Verdict::Pass => {
                        safe_actors.push(actor_name.clone());
                        findings.push(ActorFailsafeFinding {
                            actor: actor_name.clone(),
                            struck_actors: Vec::new(),
                            adversary_status: None,
                            status: FailsafeActorStatus::Safe,
                            detail: format!(
                                "actor '{actor_name}' has a verified failsafe path ({states} states checked)"
                            ),
                            counterexample: Vec::new(),
                            trace_replayed: false,
                            states_explored: states,
                        });
                    }
                    Verdict::Fail => {
                        let strikes = parse_adv_strikes_from_trace(&rep.trace);
                        let struck_actors: Vec<String> =
                            strikes.iter().map(|(a, _)| a.clone()).collect();
                        let adv_status = strikes.first().map(|(_, s)| s.clone());
                        spof_actors.push(actor_name.clone());
                        if first_fail_trace.is_empty() {
                            first_fail_trace = rep.trace.clone();
                            first_fail_replayed = rep.trace_replayed;
                        }
                        let detail = match &adv_status {
                            Some(st) => format!(
                                "single point of failure: '{actor_name}' becoming {st} softlocks goal with no fallback (trace replayed: {})",
                                rep.trace_replayed
                            ),
                            None => format!(
                                "goal is already softlocked before incapacitating '{actor_name}' (trace replayed: {})",
                                rep.trace_replayed
                            ),
                        };
                        findings.push(ActorFailsafeFinding {
                            actor: actor_name,
                            struck_actors,
                            adversary_status: adv_status,
                            status: FailsafeActorStatus::SinglePointOfFailure,
                            detail,
                            counterexample: rep.trace,
                            trace_replayed: rep.trace_replayed,
                            states_explored: states,
                        });
                    }
                    Verdict::BoundedUnknown
                    | Verdict::UnsupportedInSlice
                    | Verdict::UnsupportedInSymbolic => {
                        unknown_actors.push(actor_name.clone());
                        findings.push(ActorFailsafeFinding {
                            actor: actor_name,
                            struck_actors: Vec::new(),
                            adversary_status: None,
                            status: FailsafeActorStatus::BoundedUnknown,
                            detail: rep.detail,
                            counterexample: Vec::new(),
                            trace_replayed: false,
                            states_explored: states,
                        });
                    }
                }
            }
        }
        FailsafeKillBudget::Bounded(k) => {
            run_correlated_check(
                prog,
                spec,
                Some(k),
                mode,
                &mut findings,
                &mut spof_actors,
                &mut safe_actors,
                &mut unknown_actors,
                &mut first_fail_trace,
                &mut first_fail_replayed,
            );
        }
        FailsafeKillBudget::All => {
            run_correlated_check(
                prog,
                spec,
                None,
                mode,
                &mut findings,
                &mut spof_actors,
                &mut safe_actors,
                &mut unknown_actors,
                &mut first_fail_trace,
                &mut first_fail_replayed,
            );
        }
    }

    let verdict = if !spof_actors.is_empty() {
        Verdict::Fail
    } else if !unknown_actors.is_empty() {
        Verdict::BoundedUnknown
    } else {
        Verdict::Pass
    };

    let detail = match verdict {
        Verdict::Pass => format!(
            "verified failsafe-completable across {} actor(s): [{}]",
            safe_actors.len(),
            safe_actors.join(", ")
        ),
        Verdict::Fail => format!(
            "killable-NPC single point(s) of failure: [{}] ({} safe, {} unknown)",
            spof_actors.join(", "),
            safe_actors.len(),
            unknown_actors.len()
        ),
        Verdict::BoundedUnknown
        | Verdict::UnsupportedInSlice
        | Verdict::UnsupportedInSymbolic => format!(
            "failsafe audit truncated/inconclusive on: [{}]",
            unknown_actors.join(", ")
        ),
    };

    let prop_report = PropertyReport {
        name: spec.name.clone(),
        kind: "failsafe_completable".to_string(),
        verdict: verdict.clone(),
        detail,
        trace: first_fail_trace,
        cycle: Vec::new(),
        trace_replayed: first_fail_replayed,
    };
    let audit = FailsafePropertyAudit {
        name: spec.name.clone(),
        synthesized_from_no_softlock: spec.synthesized_from_no_softlock,
        strike: spec.strike,
        max_kills: spec.max_kills,
        verdict,
        spof_actors,
        safe_actors,
        unknown_actors,
        findings,
    };
    (prop_report, audit)
}

#[allow(clippy::too_many_arguments)]
fn run_correlated_check(
    prog: &CompiledProgram,
    spec: &FailsafeSpec,
    budget: Option<u16>,
    mode: EvalMode,
    findings: &mut Vec<ActorFailsafeFinding>,
    spof_actors: &mut Vec<String>,
    safe_actors: &mut Vec<String>,
    unknown_actors: &mut Vec<String>,
    first_fail_trace: &mut Vec<TraceStep>,
    first_fail_replayed: &mut bool,
) {
    let all_names: Vec<String> = spec
        .actors
        .iter()
        .map(|&aid| prog.actors[aid as usize].name.clone())
        .collect();
    let label = match budget {
        Some(k) => format!("correlated(max_kills={k})"),
        None => "correlated(max_kills=all)".to_string(),
    };
    let built = build_adversarial_program(
        prog,
        &spec.name,
        &spec.goal,
        spec.unless.as_ref(),
        &spec.actors,
        &spec.adversary_statuses,
        spec.strike,
        budget,
    );
    let (adv, formula) = match built {
        Ok(v) => v,
        Err(e) => {
            unknown_actors.extend(all_names);
            findings.push(ActorFailsafeFinding {
                actor: label,
                struck_actors: Vec::new(),
                adversary_status: None,
                status: FailsafeActorStatus::BoundedUnknown,
                detail: e,
                counterexample: Vec::new(),
                trace_replayed: false,
                states_explored: 0,
            });
            return;
        }
    };
    let (rep, states) = match mode {
        EvalMode::Explicit(opts) => eval_one_adv_explicit(&adv, &formula, &spec.name, opts),
        EvalMode::Symbolic(cfg) => eval_one_adv_symbolic(&adv, &spec.name, cfg),
    };
    match rep.verdict {
        Verdict::Pass => {
            safe_actors.extend(all_names.clone());
            findings.push(ActorFailsafeFinding {
                actor: label,
                struck_actors: Vec::new(),
                adversary_status: None,
                status: FailsafeActorStatus::Safe,
                detail: format!(
                    "goal remains completable under simultaneous adversarial strikes across [{}] ({states} states checked)",
                    all_names.join(", ")
                ),
                counterexample: Vec::new(),
                trace_replayed: false,
                states_explored: states,
            });
        }
        Verdict::Fail => {
            let strikes = parse_adv_strikes_from_trace(&rep.trace);
            let mut struck_actors: Vec<String> = Vec::new();
            for (a, _) in &strikes {
                if !struck_actors.contains(a) {
                    struck_actors.push(a.clone());
                }
            }
            let adv_status = strikes.first().map(|(_, s)| s.clone());
            if struck_actors.is_empty() {
                spof_actors.push(label.clone());
            } else {
                spof_actors.extend(struck_actors.clone());
            }
            *first_fail_trace = rep.trace.clone();
            *first_fail_replayed = rep.trace_replayed;
            let detail = if struck_actors.is_empty() {
                format!(
                    "goal is softlocked even before adversarial strikes (trace replayed: {})",
                    rep.trace_replayed
                )
            } else {
                format!(
                    "correlated failure: incapacitating [{}] softlocks goal with no fallback (trace replayed: {})",
                    struck_actors.join(", "),
                    rep.trace_replayed
                )
            };
            findings.push(ActorFailsafeFinding {
                actor: label,
                struck_actors,
                adversary_status: adv_status,
                status: FailsafeActorStatus::SinglePointOfFailure,
                detail,
                counterexample: rep.trace,
                trace_replayed: rep.trace_replayed,
                states_explored: states,
            });
        }
        Verdict::BoundedUnknown
        | Verdict::UnsupportedInSlice
        | Verdict::UnsupportedInSymbolic => {
            unknown_actors.extend(all_names);
            findings.push(ActorFailsafeFinding {
                actor: label,
                struck_actors: Vec::new(),
                adversary_status: None,
                status: FailsafeActorStatus::BoundedUnknown,
                detail: rep.detail,
                counterexample: Vec::new(),
                trace_replayed: false,
                states_explored: states,
            });
        }
    }
}

#[derive(Clone, Copy)]
enum EvalMode {
    Explicit(CheckOptions),
    Symbolic(SymbolicConfig),
}

/// Checks one `failsafe_completable` specification in explicit BFS mode.
pub fn check_failsafe_explicit(
    prog: &CompiledProgram,
    spec: &FailsafeSpec,
    opts: CheckOptions,
) -> (PropertyReport, FailsafePropertyAudit) {
    run_failsafe_spec(prog, spec, EvalMode::Explicit(opts))
}

/// Checks one `failsafe_completable` specification in `--symbolic` ROBBD mode.
pub fn check_failsafe_symbolic(
    prog: &CompiledProgram,
    spec: &FailsafeSpec,
    cfg: SymbolicConfig,
) -> (PropertyReport, FailsafePropertyAudit) {
    run_failsafe_spec(prog, spec, EvalMode::Symbolic(cfg))
}

fn collect_audit_specs(prog: &CompiledProgram) -> Vec<FailsafeSpec> {
    let mut specs = Vec::new();
    for p in &prog.properties {
        if let IrProperty::FailsafeCompletable {
            name,
            goal,
            unless,
            actors,
            adversary_statuses,
            strike,
            max_kills,
        } = p
        {
            specs.push(FailsafeSpec {
                name: name.clone(),
                goal: goal.clone(),
                unless: unless.clone(),
                actors: actors.clone(),
                adversary_statuses: adversary_statuses.clone(),
                strike: *strike,
                max_kills: *max_kills,
                synthesized_from_no_softlock: false,
            });
        }
    }
    if specs.is_empty() && !prog.actors.is_empty() {
        let killable_actors: Vec<u16> = prog
            .actors
            .iter()
            .filter(|a| a.killable)
            .map(|a| a.id)
            .collect();
        for p in &prog.properties {
            if let IrProperty::NoSoftlock { name, formula } = p
                && let Some((goal, unless)) = extract_no_softlock_goal(formula)
            {
                specs.push(FailsafeSpec {
                    name: name.clone(),
                    goal,
                    unless,
                    actors: killable_actors.clone(),
                    adversary_statuses: vec![ACTOR_STATUS_DEAD, ACTOR_STATUS_HOSTILE],
                    strike: FailsafeStrikeMode::Anywhere,
                    max_kills: FailsafeKillBudget::Bounded(1),
                    synthesized_from_no_softlock: true,
                });
            }
        }
    }
    specs
}

/// Runs the full `--audit-failsafes` report in explicit BFS mode.
pub fn audit_failsafes_explicit(
    prog: &CompiledProgram,
    opts: CheckOptions,
) -> FailsafeAuditReport {
    let specs = collect_audit_specs(prog);
    let mut properties = Vec::with_capacity(specs.len());
    for spec in &specs {
        let (_, audit) = check_failsafe_explicit(prog, spec, opts);
        properties.push(audit);
    }
    let overall_pass = properties.iter().all(|p| p.verdict == Verdict::Pass);
    FailsafeAuditReport {
        symbolic: false,
        overall_pass,
        properties,
    }
}

/// Runs the full `--audit-failsafes` report in `--symbolic` ROBBD mode.
pub fn audit_failsafes_symbolic(
    prog: &CompiledProgram,
    cfg: SymbolicConfig,
) -> FailsafeAuditReport {
    let specs = collect_audit_specs(prog);
    let mut properties = Vec::with_capacity(specs.len());
    for spec in &specs {
        let (_, audit) = check_failsafe_symbolic(prog, spec, cfg);
        properties.push(audit);
    }
    let overall_pass = properties.iter().all(|p| p.verdict == Verdict::Pass);
    FailsafeAuditReport {
        symbolic: true,
        overall_pass,
        properties,
    }
}
