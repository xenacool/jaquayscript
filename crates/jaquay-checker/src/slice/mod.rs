//! First-class compositional slicing and sound variable abstraction (`slice` / `abstract`).
//!
//! Given a declared slice `slice Name { abstract v1, v2, ...; }` (or an explicit `BitSet256`
//! variable mask), this module constructs a **sound over-approximate abstract program** `M_abs`
//! satisfying the simulation relation `M_conc ⪯ M_abs` under the projection `α` that pins every
//! abstracted variable `v ∈ A` to its canonical initial value:
//!
//! - Every concrete initial state projects to an abstract initial state (`α(s₀) ∈ Init(M_abs)`).
//! - Every guard/precondition/nav-edge/choice condition reading any variable in `A` is relaxed to
//!   `true` (unconstrained).
//! - Every `if (cond)` reading any variable in `A` becomes an atomic nondeterministic branch
//!   exploring both `then` and `else` paths (using `IrActionStmt::Nondet` in actions and
//!   `DialogueInstr::NondetBranch` in dialogue nodes so transitions are never split).
//! - Every write to `v ∈ A` is dropped (becoming a stutter step — never deleting the enclosing
//!   action so non-stutter-invariant `transition_invariant` checks remain sound!).
//! - Direct RHS dataflow from an abstracted variable into a retained concrete variable
//!   (`concrete_x = f(abstract_a)`) **fails closed** with [`SliceError::DataflowLeak`] rather than
//!   silently inventing unsound values or masking concrete overflow violations.
//! - **Honest preservation semantics (zero false-positive safety proofs):**
//!   - Universal safety properties over retained concrete variables (`invariant`,
//!     `transition_invariant`, Safety-ACTL `ctl` using only positive `AG`/`AX`/`AW`/`AR` and
//!     negative `EF`/`EX`/`EU`/`ER`, and `temporal` `Always(p)` without fairness) are preserved:
//!     **`Pass` on the slice mathematically implies `Pass` on the full unpruned spec.**
//!   - Existential / liveness properties (`no_softlock`, `deadlock_free`, `AF`/`AU`, `EF`/`EX`,
//!     liveness `temporal`) and any property referencing an abstracted variable are NOT claimed as
//!     proven by over-approximation: `reachable` is promoted to `Pass` **only** if its witness
//!     independently replays on the full concrete program; all other unpreserved properties receive
//!     [`Verdict::UnsupportedInSlice`] with an explicit soundness explanation.
//!   - Whenever a universal safety property fails on the slice, the checker attempts to replay its
//!     counterexample on the full concrete program and sets `confirmed_concrete` to `Some(true)`
//!     (real concrete bug) or `Some(false)` (potentially spurious abstract counterexample).

use crate::{
    CheckConfig, CheckOptions, NavCache, PropertyReport, StateGraph, Verdict, check_ctl,
    check_invariant, check_reachable, check_transition_invariant,
};
use jaquay_ir::{BitSet256, CompiledProgram, IrCtlFormula, IrLtlProp, IrProperty};
use serde::{Deserialize, Serialize};
mod abstract_prog;
mod replay;

pub use abstract_prog::build_abstract_program;
pub(crate) use abstract_prog::expr_depends_on_abstract;
use abstract_prog::abstract_var_names_in_expr;
use replay::{
    confirm_invariant_failure_concrete, confirm_reachable_witness_concrete,
    confirm_transition_failure_concrete,
};

const SLICE_TAG_PREFIX: &str = "__slice_";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SliceError {
    UnknownSlice(String),
    DataflowLeak {
        slice: String,
        concrete_var: String,
        abstracted_vars: Vec<String>,
        context: String,
    },
}

impl std::fmt::Display for SliceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SliceError::UnknownSlice(name) => write!(f, "unknown slice '{name}'"),
            SliceError::DataflowLeak {
                slice,
                concrete_var,
                abstracted_vars,
                context,
            } => write!(
                f,
                "unsound dataflow in slice '{slice}': concrete variable '{concrete_var}' depends on abstracted variable(s) [{}] in {context}; add '{concrete_var}' to the slice's `abstract` list",
                abstracted_vars.join(", ")
            ),
        }
    }
}

impl std::error::Error for SliceError {}

/// Receipt of every relaxation made while constructing the sound abstract program.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SliceAbstractionReceipt {
    pub slice_name: String,
    pub abstracted_vars: Vec<String>,
    pub retained_vars: Vec<String>,
    pub over_approximations: Vec<String>,
    pub skipped_assertions: Vec<String>,
}

/// Per-property result from verifying a slice, carrying explicit preservation and concrete-replay
/// confirmation metadata.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SlicePropertyReport {
    pub report: PropertyReport,
    /// True iff `Pass` on the over-approximate slice is mathematically sound for the concrete spec.
    pub preserved_by_slice: bool,
    /// For failing safety properties or `reachable` witnesses:
    /// - `Some(true)`  = independently reproduced on the original unpruned concrete program.
    /// - `Some(false)` = did not reproduce on the concrete program (potentially spurious).
    /// - `None`        = not applicable (passed safety property or unsupported property).
    pub confirmed_concrete: Option<bool>,
    pub soundness_note: String,
}

/// Complete verification report for a single named slice.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SliceReport {
    pub slice_name: String,
    pub abstracted_vars: Vec<String>,
    pub retained_vars: Vec<String>,
    pub over_approximations: Vec<String>,
    pub skipped_assertions: Vec<String>,
    pub states_explored: usize,
    pub transitions_explored: usize,
    pub truncated: bool,
    pub max_states: usize,
    pub runtime_errors: Vec<PropertyReport>,
    pub properties: Vec<SlicePropertyReport>,
    pub checked_count: usize,
    pub unsupported_count: usize,
    /// True iff exploration did not truncate, no runtime contract errors fired, at least one
    /// slice-compatible property was checked, and every checked property passed.
    pub overall_pass: bool,
}


/// Checks whether a CTL formula belongs to **Safety-ACTL**, which is mathematically preserved by
/// over-approximate simulation even in the presence of concrete deadlocks:
/// - Positive polarity allows `AG`, `AX`, `AW`, `AR` (universal safety operators; NOT `AF`/`AU`,
///   which require totality of the concrete model, and NOT existential `EF`/`EX`/`EG`/`EU`/`EW`/`ER`).
/// - Negative polarity (under odd `Not` or LHS of `Implies`) flips duals cleanly: allows `EF`,
///   `EX`, `EU`, `ER` (since `!EF p == AG !p`, `!EX p == AX !p`, etc.).
pub(crate) fn is_safety_actl(f: &IrCtlFormula, negated: bool) -> bool {
    match f {
        IrCtlFormula::Atom(_) => true,
        IrCtlFormula::Not(a) => is_safety_actl(a, !negated),
        IrCtlFormula::And(a, b) | IrCtlFormula::Or(a, b) => {
            is_safety_actl(a, negated) && is_safety_actl(b, negated)
        }
        IrCtlFormula::Implies(a, b) => is_safety_actl(a, !negated) && is_safety_actl(b, negated),
        IrCtlFormula::AG(a) | IrCtlFormula::AX(a) => !negated && is_safety_actl(a, false),
        IrCtlFormula::AW(a, b) | IrCtlFormula::AR(a, b) => {
            !negated && is_safety_actl(a, false) && is_safety_actl(b, false)
        }
        IrCtlFormula::EF(a) | IrCtlFormula::EX(a) => negated && is_safety_actl(a, true),
        IrCtlFormula::EU(a, b) | IrCtlFormula::ER(a, b) => {
            negated && is_safety_actl(a, true) && is_safety_actl(b, true)
        }
        // AF/AU (positive) and EG/EW (negative) are liveness/totality-sensitive and NOT preserved
        // across over-approximations that can add transitions out of concrete deadlocks.
        IrCtlFormula::AF(_)
        | IrCtlFormula::AU(_, _)
        | IrCtlFormula::EG(_)
        | IrCtlFormula::EW(_, _) => false,
    }
}

fn ctl_depends_on_abstract(
    prog: &CompiledProgram,
    f: &IrCtlFormula,
    abstract_mask: BitSet256,
    nav_dep: bool,
) -> bool {
    match f {
        IrCtlFormula::Atom(e) => expr_depends_on_abstract(prog, e, abstract_mask, nav_dep),
        IrCtlFormula::Not(a)
        | IrCtlFormula::EX(a)
        | IrCtlFormula::AX(a)
        | IrCtlFormula::EF(a)
        | IrCtlFormula::AF(a)
        | IrCtlFormula::EG(a)
        | IrCtlFormula::AG(a) => ctl_depends_on_abstract(prog, a, abstract_mask, nav_dep),
        IrCtlFormula::And(a, b)
        | IrCtlFormula::Or(a, b)
        | IrCtlFormula::Implies(a, b)
        | IrCtlFormula::EU(a, b)
        | IrCtlFormula::AU(a, b)
        | IrCtlFormula::EW(a, b)
        | IrCtlFormula::AW(a, b)
        | IrCtlFormula::ER(a, b)
        | IrCtlFormula::AR(a, b) => {
            ctl_depends_on_abstract(prog, a, abstract_mask, nav_dep)
                || ctl_depends_on_abstract(prog, b, abstract_mask, nav_dep)
        }
    }
}


/// Checks a single named slice declared in `prog.slices`.
pub fn check_program_slice(
    prog: &CompiledProgram,
    slice_name: &str,
    opts: CheckOptions,
) -> Result<SliceReport, SliceError> {
    let slice = prog
        .slices
        .iter()
        .find(|s| s.name == slice_name)
        .ok_or_else(|| SliceError::UnknownSlice(slice_name.to_string()))?;
    check_program_with_abstract_vars(prog, &slice.name, slice.abstract_mask, opts)
}

/// Checks all slices declared in `prog.slices`, returning one [`SliceReport`] per slice.
pub fn check_all_slices(
    prog: &CompiledProgram,
    opts: CheckOptions,
) -> Result<Vec<SliceReport>, SliceError> {
    let mut reports = Vec::with_capacity(prog.slices.len());
    for slice in &prog.slices {
        reports.push(check_program_with_abstract_vars(
            prog,
            &slice.name,
            slice.abstract_mask,
            opts,
        )?);
    }
    Ok(reports)
}

/// Checks `prog` under an arbitrary sound variable abstraction mask `abstract_mask`.
pub fn check_program_with_abstract_vars(
    prog: &CompiledProgram,
    slice_name: &str,
    abstract_mask: BitSet256,
    opts: CheckOptions,
) -> Result<SliceReport, SliceError> {
    let (abs_prog, receipt) = build_abstract_program(prog, abstract_mask, slice_name)?;
    let cfg = CheckConfig {
        max_states: opts.max_states,
    };
    let (graph, _coverage) =
        StateGraph::explore_with_options_inner(&abs_prog, abs_prog.initial_states(), opts);
    let mut nav_cache = NavCache::new(graph.states.len(), abs_prog.regions.len());

    let loc_abstracted = prog
        .loc_var_id
        .is_some_and(|id| abstract_mask.contains(id as u32));
    let nav_dep = loc_abstracted
        || prog
            .nav_edges
            .iter()
            .any(|e| e.guard.read_var_mask().intersects(abstract_mask));

    let mut runtime_errors = Vec::new();
    if let Some((sid, lbl, viol)) = graph.runtime_violations.first() {
        let (root_sid, labels) =
            graph.trace_root_and_labels_with_step(&abs_prog, *sid, lbl.clone());
        let (trace, replayed) =
            graph.format_and_verify_trace_from(&abs_prog, &graph.states[root_sid], &labels, true);
        runtime_errors.push(PropertyReport {
            name: "RuntimeContracts".into(),
            kind: "contract".into(),
            verdict: Verdict::Fail,
            detail: format!("runtime contract/bounds violation in slice '{slice_name}': {viol:?}"),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        });
    }

    let abs_list = if receipt.abstracted_vars.is_empty() {
        "<none>".to_string()
    } else {
        receipt.abstracted_vars.join(", ")
    };

    let mut properties = Vec::with_capacity(prog.properties.len());
    let mut checked_count = 0usize;
    let mut unsupported_count = 0usize;

    for prop in &prog.properties {
        let slice_prop = match prop {
            IrProperty::Invariant { name, expr } => {
                if expr_depends_on_abstract(prog, expr, abstract_mask, nav_dep) {
                    unsupported_count += 1;
                    unsupported_slice_prop(
                        name,
                        "invariant",
                        format!(
                            "references abstracted variable(s) [{}]; not checkable in slice '{slice_name}'",
                            abstract_var_names_in_expr(prog, expr, abstract_mask, nav_dep)
                                .join(", ")
                        ),
                    )
                } else {
                    checked_count += 1;
                    let mut rep =
                        check_invariant(&abs_prog, &graph, name, expr, &mut nav_cache);
                    let confirmed = if rep.verdict == Verdict::Fail {
                        let c = confirm_invariant_failure_concrete(
                            prog,
                            &abs_prog,
                            &graph,
                            abstract_mask,
                            expr,
                        );
                        annotate_slice_failure(&mut rep, c, &abs_list);
                        Some(c)
                    } else {
                        None
                    };
                    SlicePropertyReport {
                        report: rep,
                        preserved_by_slice: true,
                        confirmed_concrete: confirmed,
                        soundness_note: format!(
                            "Universal safety invariant over retained vars: PASS on slice '{slice_name}' (abstracting [{abs_list}]) soundly implies PASS on the full concrete spec."
                        ),
                    }
                }
            }
            IrProperty::TransitionInvariant { name, expr } => {
                if expr_depends_on_abstract(prog, expr, abstract_mask, nav_dep) {
                    unsupported_count += 1;
                    unsupported_slice_prop(
                        name,
                        "transition_invariant",
                        format!(
                            "references abstracted variable(s) [{}]; not checkable in slice '{slice_name}'",
                            abstract_var_names_in_expr(prog, expr, abstract_mask, nav_dep)
                                .join(", ")
                        ),
                    )
                } else {
                    checked_count += 1;
                    let mut rep = check_transition_invariant(&abs_prog, &graph, name, expr);
                    let confirmed = if rep.verdict == Verdict::Fail {
                        let c = confirm_transition_failure_concrete(
                            prog,
                            &abs_prog,
                            &graph,
                            abstract_mask,
                            expr,
                        );
                        annotate_slice_failure(&mut rep, c, &abs_list);
                        Some(c)
                    } else {
                        None
                    };
                    SlicePropertyReport {
                        report: rep,
                        preserved_by_slice: true,
                        confirmed_concrete: confirmed,
                        soundness_note: format!(
                            "Universal transition invariant over retained vars (stutter-preserving): PASS on slice '{slice_name}' (abstracting [{abs_list}]) soundly implies PASS on the full concrete spec."
                        ),
                    }
                }
            }
            IrProperty::Ctl { name, formula } | IrProperty::NoSoftlock { name, formula } => {
                let kind = if matches!(prop, IrProperty::NoSoftlock { .. }) {
                    "no_softlock"
                } else {
                    "ctl"
                };
                if ctl_depends_on_abstract(prog, formula, abstract_mask, nav_dep) {
                    unsupported_count += 1;
                    unsupported_slice_prop(
                        name,
                        kind,
                        format!(
                            "formula references abstracted variable(s) in slice '{slice_name}'"
                        ),
                    )
                } else if !is_safety_actl(formula, false) {
                    unsupported_count += 1;
                    unsupported_slice_prop(
                        name,
                        kind,
                        format!(
                            "formula contains existential/liveness quantifiers (e.g. EF/EX/AF/AU) not preserved by over-approximate slicing (abstracted: [{abs_list}])"
                        ),
                    )
                } else {
                    checked_count += 1;
                    let mut rep =
                        check_ctl(&abs_prog, &graph, name, kind, formula, &mut nav_cache);
                    let confirmed = if rep.verdict == Verdict::Fail {
                        // Conservative: Safety-ACTL tree witnesses may be spurious on over-approximate slices.
                        let c = false;
                        annotate_slice_failure(&mut rep, c, &abs_list);
                        Some(c)
                    } else {
                        None
                    };
                    SlicePropertyReport {
                        report: rep,
                        preserved_by_slice: true,
                        confirmed_concrete: confirmed,
                        soundness_note: format!(
                            "Safety-ACTL formula over retained vars: PASS on slice '{slice_name}' (abstracting [{abs_list}]) soundly implies PASS on the full concrete spec."
                        ),
                    }
                }
            }
            IrProperty::Reachable { name, expr } => {
                if expr_depends_on_abstract(prog, expr, abstract_mask, nav_dep) {
                    unsupported_count += 1;
                    unsupported_slice_prop(
                        name,
                        "reachable",
                        format!(
                            "references abstracted variable(s) [{}]; not checkable in slice '{slice_name}'",
                            abstract_var_names_in_expr(prog, expr, abstract_mask, nav_dep)
                                .join(", ")
                        ),
                    )
                } else {
                    checked_count += 1;
                    let mut rep = check_reachable(&abs_prog, &graph, name, expr, &mut nav_cache);
                    match rep.verdict {
                        Verdict::Fail => {
                            // Unreachability (`AG !expr`) IS universal safety! If unreachable in
                            // M_abs (over-approximation), it is guaranteed unreachable in M_conc!
                            rep.detail = format!(
                                "{} (sound in slice '{}': unreachable in over-approximation implies unreachable in concrete spec)",
                                rep.detail, slice_name
                            );
                            SlicePropertyReport {
                                report: rep,
                                preserved_by_slice: true,
                                confirmed_concrete: Some(true),
                                soundness_note: format!(
                                    "Unreachability (`AG !p`) is preserved by over-approximation: FAIL on slice '{slice_name}' proves unreachable on concrete spec."
                                ),
                            }
                        }
                        Verdict::Pass => {
                            // Reachability witness in M_abs may be spurious; ONLY report Pass if
                            // independently confirmed on the full concrete program!
                            let concrete_hit = confirm_reachable_witness_concrete(
                                prog,
                                &abs_prog,
                                &graph,
                                abstract_mask,
                                expr,
                            );
                            if let Some(concrete_trace) = concrete_hit {
                                rep.trace = concrete_trace;
                                rep.trace_replayed = true;
                                rep.detail = format!(
                                    "{} (witness independently confirmed on full concrete program)",
                                    rep.detail
                                );
                                SlicePropertyReport {
                                    report: rep,
                                    preserved_by_slice: true,
                                    confirmed_concrete: Some(true),
                                    soundness_note: format!(
                                        "Reachability witness discovered in slice '{slice_name}' and independently replayed on the full concrete program."
                                    ),
                                }
                            } else {
                                rep.verdict = Verdict::UnsupportedInSlice;
                                rep.detail = format!(
                                    "abstract witness found in slice '{slice_name}' (abstracting [{abs_list}]) did not replay on the concrete program (potentially spurious); not promoted to PASS"
                                );
                                SlicePropertyReport {
                                    report: rep,
                                    preserved_by_slice: false,
                                    confirmed_concrete: Some(false),
                                    soundness_note: format!(
                                        "Existential reachability witness in slice '{slice_name}' failed concrete replay; withheld to prevent false-positive reachability proof."
                                    ),
                                }
                            }
                        }
                        Verdict::BoundedUnknown
                        | Verdict::UnsupportedInSlice
                        | Verdict::UnsupportedInSymbolic => SlicePropertyReport {
                            report: rep,
                            preserved_by_slice: false,
                            confirmed_concrete: None,
                            soundness_note: format!(
                                "Slice '{slice_name}' truncated before settling reachability."
                            ),
                        },
                    }
                }
            }
            IrProperty::DeadlockFree { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "deadlock_free",
                    format!(
                        "over-approximate slicing (abstracting [{abs_list}]) can add spurious outgoing edges that mask concrete deadlocks; verify on the concrete model or a non-abstracting slice"
                    ),
                )
            }
            IrProperty::Temporal {
                name,
                fairness,
                prop: ltl,
            } => {
                // Only fairness-free `Always(p)` over retained concrete vars is pure safety.
                match ltl {
                    IrLtlProp::Always(expr)
                        if fairness.is_empty()
                            && !expr_depends_on_abstract(prog, expr, abstract_mask, nav_dep) =>
                    {
                        checked_count += 1;
                        let mut rep =
                            check_invariant(&abs_prog, &graph, name, expr, &mut nav_cache);
                        rep.kind = "temporal(always)".into();
                        let confirmed = if rep.verdict == Verdict::Fail {
                            let c = confirm_invariant_failure_concrete(
                                prog,
                                &abs_prog,
                                &graph,
                                abstract_mask,
                                expr,
                            );
                            annotate_slice_failure(&mut rep, c, &abs_list);
                            Some(c)
                        } else {
                            None
                        };
                        SlicePropertyReport {
                            report: rep,
                            preserved_by_slice: true,
                            confirmed_concrete: confirmed,
                            soundness_note: format!(
                                "Fairness-free temporal safety `always p` over retained vars: PASS on slice '{slice_name}' (abstracting [{abs_list}]) soundly implies PASS on the full concrete spec."
                            ),
                        }
                    }
                    _ => {
                        unsupported_count += 1;
                        unsupported_slice_prop(
                            name,
                            "temporal",
                            format!(
                                "temporal liveness/fairness property (or references abstracted vars [{abs_list}]) is not preserved by over-approximate slicing"
                            ),
                        )
                    }
                }
            }
            IrProperty::MeaningfulChoice { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "meaningful_choice",
                    "braided convergence property is not preserved by over-approximate slicing; verify on concrete or --symbolic model".into(),
                )
            }
            IrProperty::ReactionCoverage { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "reaction_coverage",
                    "braided reaction coverage property is not preserved by over-approximate slicing; verify on concrete or --symbolic model".into(),
                )
            }
            IrProperty::ProbMin { name, .. }
            | IrProperty::ProbMax { name, .. }
            | IrProperty::ChoiceImpact { name, .. } => {
                let kind = match prop {
                    IrProperty::ProbMin { .. } => "prob_min",
                    IrProperty::ProbMax { .. } => "prob_max",
                    _ => "choice_impact",
                };
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    kind,
                    "probabilistic MDP/DTMC property is not preserved by over-approximate slicing; verify on concrete model via `jaquay check` or `jaquay stats`".into(),
                )
            }
            IrProperty::FailsafeCompletable { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "failsafe_completable",
                    "adversarial failsafe reachability (`AG (!unless => EF goal)`) contains existential `EF` and is not preserved by over-approximate slicing; verify on concrete or `--symbolic` model".into(),
                )
            }
            IrProperty::MissableAfter { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "missable_after",
                    "intentional missable contract (`EF (!C && T)` and `AG (!C => EF T)`) contains existential `EF` and is not preserved by over-approximate slicing; verify on concrete or `--symbolic` model".into(),
                )
            }
            IrProperty::RestSafe { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "rest_safe",
                    "rest/exhaustion anti-starvation (`AG(... => E[... U ...])`) contains existential `EU` and is not preserved by over-approximate slicing; verify on concrete or `--symbolic` model".into(),
                )
            }
            IrProperty::DeadlineFeasible { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "deadline_feasible",
                    "deadline feasibility (`EF(target && !deadline_passed)`) contains existential `EF` and is not preserved by over-approximate slicing; verify on concrete or `--symbolic` model".into(),
                )
            }
            IrProperty::CoReachable { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "co_reachable",
                    "single-run co-reachability (`EF(A && EF B) || EF(B && EF A)`) contains existential `EF` and is not preserved by over-approximate slicing; verify on concrete or `--symbolic` model".into(),
                )
            }
            IrProperty::MutuallyExclusive { name, .. } => {
                unsupported_count += 1;
                unsupported_slice_prop(
                    name,
                    "mutually_exclusive",
                    "single-run mutual exclusivity is not preserved inside over-approximate slices; verify on concrete or `--symbolic` model".into(),
                )
            }
        };
        properties.push(slice_prop);
    }

    let overall_pass = runtime_errors.is_empty()
        && !graph.truncated
        && checked_count > 0
        && properties.iter().all(|p| {
            matches!(
                p.report.verdict,
                Verdict::Pass | Verdict::UnsupportedInSlice
            )
        });

    Ok(SliceReport {
        slice_name: receipt.slice_name,
        abstracted_vars: receipt.abstracted_vars,
        retained_vars: receipt.retained_vars,
        over_approximations: receipt.over_approximations,
        skipped_assertions: receipt.skipped_assertions,
        states_explored: graph.states.len(),
        transitions_explored: graph.edges.iter().map(|e| e.len()).sum(),
        truncated: graph.truncated,
        max_states: cfg.max_states,
        runtime_errors,
        properties,
        checked_count,
        unsupported_count,
        overall_pass,
    })
}

fn unsupported_slice_prop(name: &str, kind: &str, reason: String) -> SlicePropertyReport {
    SlicePropertyReport {
        report: PropertyReport {
            name: name.to_string(),
            kind: kind.to_string(),
            verdict: Verdict::UnsupportedInSlice,
            detail: reason.clone(),
            trace: Vec::new(),
            cycle: Vec::new(),
            trace_replayed: false,
        },
        preserved_by_slice: false,
        confirmed_concrete: None,
        soundness_note: reason,
    }
}

fn annotate_slice_failure(rep: &mut PropertyReport, confirmed: bool, abs_list: &str) {
    if confirmed {
        rep.detail = format!(
            "{} [CONFIRMED on full concrete program]",
            rep.detail
        );
    } else {
        rep.detail = format!(
            "{} [abstract counterexample — did not replay on concrete program; potentially spurious due to abstracted vars [{abs_list}]]",
            rep.detail
        );
    }
}

