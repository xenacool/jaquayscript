//! Coverage-guided bounded fuzzer and sound local-component softlock prober.
//!
//! Hard-Core Contract (I-R2):
//! - Every reported failure (`invariant`, `transition_invariant`, `deadlock_free`,
//!   `no_softlock`, or runtime violation) is independently replayed through
//!   `jaquay_ir::replay_trace` (`trace_replayed == true`).
//! - Softlock findings are ONLY emitted when a local forward BFS from a reached state
//!   exhausts its entire closed forward component (`local_truncated == false`) without
//!   hitting any goal state — guaranteeing zero false positives.
//! - A bug-free fuzz run NEVER produces `Verdict::Pass` and NEVER promotes
//!   `Verdict::BoundedUnknown` to `Verdict::Pass`.

use crate::{CheckConfig, CheckReport, PropertyReport, TraceStep, Verdict, check_program};
use jaquay_ir::{
    CompiledProgram, EvalCtx, IrCtlFormula, IrProperty, TransitionLabel, WorldState, eval_bool,
    replay_trace, step_all_enabled,
};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct FuzzConfig {
    pub max_steps: usize,
    pub max_restarts: usize,
    pub max_depth: usize,
    pub seed: u64,
    /// State cap for each sound local-component softlock probe.
    pub softlock_probe_budget: usize,
    /// Launch a softlock probe every N executed fuzz steps.
    pub softlock_probe_interval: usize,
}

impl Default for FuzzConfig {
    fn default() -> Self {
        Self {
            max_steps: 25_000,
            max_restarts: 250,
            max_depth: 120,
            seed: 0x517c_c1b7_2722_0a95,
            softlock_probe_budget: 2_500,
            softlock_probe_interval: 20,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FuzzReport {
    pub steps_executed: usize,
    pub restarts_executed: usize,
    pub unique_states_seen: usize,
    pub seed: u64,
    pub runtime_errors: Vec<PropertyReport>,
    pub findings: Vec<PropertyReport>,
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn format_and_replay(
    prog: &CompiledProgram,
    labels: &[TransitionLabel],
    expect_runtime_violation: bool,
) -> (Vec<TraceStep>, bool) {
    let replayed = match replay_trace(prog, labels) {
        Ok((_, viol)) => {
            if expect_runtime_violation {
                viol.is_some()
            } else {
                viol.is_none()
            }
        }
        Err(_) => false,
    };

    let mut steps = Vec::with_capacity(labels.len() + 1);
    let mut cur = prog.initial_state();
    steps.push(TraceStep {
        action: "<init>".into(),
        state_summary: prog.format_state(&cur),
    });
    for lbl in labels {
        let enabled = step_all_enabled(prog, &cur);
        if let Some(m) = enabled.into_iter().find(|s| &s.label == lbl) {
            cur = m.next_state;
            steps.push(TraceStep {
                action: prog.format_label(lbl),
                state_summary: prog.format_state(&cur),
            });
        } else {
            break;
        }
    }
    (steps, replayed)
}

/// Extracts `(pre_formula, goal_formula)` from canonical anti-softlock CTL formulas:
/// - `AG (pre => EF goal)`
/// - `AG (EF goal)`
fn extract_softlock_goal(formula: &IrCtlFormula) -> Option<(Option<&IrCtlFormula>, &IrCtlFormula)> {
    let IrCtlFormula::AG(inner) = formula else {
        return None;
    };
    match inner.as_ref() {
        IrCtlFormula::EF(goal) => Some((None, goal.as_ref())),
        IrCtlFormula::Implies(pre, rhs) => {
            if let IrCtlFormula::EF(goal) = rhs.as_ref() {
                Some((Some(pre.as_ref()), goal.as_ref()))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn eval_state_ctl_atom(prog: &CompiledProgram, state: &WorldState, f: &IrCtlFormula) -> Option<bool> {
    match f {
        IrCtlFormula::Atom(e) => eval_bool(e, EvalCtx::new(prog, state)).ok(),
        IrCtlFormula::Not(a) => Some(!eval_state_ctl_atom(prog, state, a)?),
        IrCtlFormula::And(a, b) => {
            Some(eval_state_ctl_atom(prog, state, a)? && eval_state_ctl_atom(prog, state, b)?)
        }
        IrCtlFormula::Or(a, b) => {
            Some(eval_state_ctl_atom(prog, state, a)? || eval_state_ctl_atom(prog, state, b)?)
        }
        IrCtlFormula::Implies(a, b) => {
            Some(!eval_state_ctl_atom(prog, state, a)? || eval_state_ctl_atom(prog, state, b)?)
        }
        _ => None,
    }
}

/// Sound local-component softlock probe:
/// Returns `Some(component_size)` ONLY if forward BFS from `start` explores the ENTIRE closed
/// reachable component within `budget` states (`truncated == false`) and ZERO states in that
/// component satisfy `goal`. Returns `None` if a goal state is reached OR if the budget is hit.
fn prove_local_softlock(
    prog: &CompiledProgram,
    start: &WorldState,
    goal: &IrCtlFormula,
    budget: usize,
) -> Option<usize> {
    if eval_state_ctl_atom(prog, start, goal) == Some(true) {
        return None;
    }
    let mut visited: HashSet<WorldState> = HashSet::new();
    let mut queue: VecDeque<WorldState> = VecDeque::new();
    visited.insert(start.clone());
    queue.push_back(start.clone());

    while let Some(st) = queue.pop_front() {
        for step in step_all_enabled(prog, &st) {
            if step.violation.is_some() {
                continue;
            }
            if eval_state_ctl_atom(prog, &step.next_state, goal) == Some(true) {
                return None;
            }
            if !visited.contains(&step.next_state) {
                if visited.len() >= budget {
                    // Inconclusive: forward component exceeded local budget — NEVER guess!
                    return None;
                }
                visited.insert(step.next_state.clone());
                queue.push_back(step.next_state);
            }
        }
    }
    // Exhausted entire closed forward component with zero goal states -> sound softlock proof!
    Some(visited.len())
}

fn check_state_invariants(
    prog: &CompiledProgram,
    state: &WorldState,
    trace: &[TransitionLabel],
    found: &mut HashMap<String, PropertyReport>,
) {
    for prop in &prog.properties {
        if let IrProperty::Invariant { name, expr } = prop {
            if found.contains_key(name) {
                continue;
            }
            if let Ok(false) = eval_bool(expr, EvalCtx::new(prog, state)) {
                let (steps, replayed) = format_and_replay(prog, trace, false);
                if replayed {
                    found.insert(
                        name.clone(),
                        PropertyReport {
                            name: name.clone(),
                            kind: "invariant".into(),
                            verdict: Verdict::Fail,
                            detail: format!(
                                "invariant violated in state ({}) [found by guided fuzzer]",
                                prog.format_state(state)
                            ),
                            trace: steps,
                            cycle: Vec::new(),
                            trace_replayed: true,
                        },
                    );
                }
            }
        }
    }
}

fn check_transition_invariants(
    prog: &CompiledProgram,
    pre: &WorldState,
    post: &WorldState,
    trace_with_step: &[TransitionLabel],
    found: &mut HashMap<String, PropertyReport>,
) {
    for prop in &prog.properties {
        if let IrProperty::TransitionInvariant { name, expr } = prop {
            if found.contains_key(name) {
                continue;
            }
            let ctx = EvalCtx {
                prog,
                state: pre,
                post_state: Some(post),
                old_vars: None,
                quant_bindings: &[],
                locals: &[],
            };
            if let Ok(false) = eval_bool(expr, ctx) {
                let (steps, replayed) = format_and_replay(prog, trace_with_step, false);
                if replayed {
                    found.insert(
                        name.clone(),
                        PropertyReport {
                            name: name.clone(),
                            kind: "transition_invariant".into(),
                            verdict: Verdict::Fail,
                            detail: format!(
                                "transition invariant violated on '{}' [found by guided fuzzer]",
                                trace_with_step
                                    .last()
                                    .map(|l| prog.format_label(l))
                                    .unwrap_or_default()
                            ),
                            trace: steps,
                            cycle: Vec::new(),
                            trace_replayed: true,
                        },
                    );
                }
            }
        }
    }
}

fn check_deadlock_at(
    prog: &CompiledProgram,
    state: &WorldState,
    trace: &[TransitionLabel],
    found: &mut HashMap<String, PropertyReport>,
) {
    for prop in &prog.properties {
        if let IrProperty::DeadlockFree { name, unless } = prop {
            if found.contains_key(name) {
                continue;
            }
            let allowed_terminal = match unless {
                Some(u) => eval_bool(u, EvalCtx::new(prog, state)).unwrap_or(false),
                None => false,
            };
            if !allowed_terminal {
                let (steps, replayed) = format_and_replay(prog, trace, false);
                if replayed {
                    found.insert(
                        name.clone(),
                        PropertyReport {
                            name: name.clone(),
                            kind: "deadlock_free".into(),
                            verdict: Verdict::Fail,
                            detail: format!(
                                "deadlock reached in state ({}) [found by guided fuzzer]",
                                prog.format_state(state)
                            ),
                            trace: steps,
                            cycle: Vec::new(),
                            trace_replayed: true,
                        },
                    );
                }
            }
        }
    }
}

fn check_softlocks_at(
    prog: &CompiledProgram,
    state: &WorldState,
    trace: &[TransitionLabel],
    budget: usize,
    found: &mut HashMap<String, PropertyReport>,
) {
    for prop in &prog.properties {
        let (name, kind, formula) = match prop {
            IrProperty::NoSoftlock { name, formula } => (name, "no_softlock", formula),
            IrProperty::Ctl { name, formula } => (name, "ctl", formula),
            _ => continue,
        };
        if found.contains_key(name) {
            continue;
        }
        let Some((pre_opt, goal)) = extract_softlock_goal(formula) else {
            continue;
        };
        if let Some(pre) = pre_opt
            && eval_state_ctl_atom(prog, state, pre) != Some(true)
        {
            continue;
        }
        if let Some(comp_size) = prove_local_softlock(prog, state, goal, budget) {
            let (steps, replayed) = format_and_replay(prog, trace, false);
            if replayed {
                found.insert(
                    name.clone(),
                    PropertyReport {
                        name: name.clone(),
                        kind: kind.into(),
                        verdict: Verdict::Fail,
                        detail: format!(
                            "SOFTLOCK PROVED at state ({}) — closed forward component ({comp_size} state(s)) has no path to goal [found by guided fuzzer]",
                            prog.format_state(state)
                        ),
                        trace: steps,
                        cycle: Vec::new(),
                        trace_replayed: true,
                    },
                );
            }
        }
    }
}

/// Runs coverage-guided fuzzing & sound local-component softlock probing over `prog`.
pub fn fuzz_program(prog: &CompiledProgram, cfg: FuzzConfig) -> FuzzReport {
    let mut rng = cfg.seed;
    let init = prog.initial_state();
    let mut seen: HashSet<WorldState> = HashSet::new();
    seen.insert(init.clone());

    let mut corpus: Vec<(WorldState, Vec<TransitionLabel>)> = vec![(init.clone(), Vec::new())];
    const MAX_CORPUS: usize = 512;

    let mut runtime_errors: Vec<PropertyReport> = Vec::new();
    let mut found_map: HashMap<String, PropertyReport> = HashMap::new();

    // Check invariants & softlock on initial state
    check_state_invariants(prog, &init, &[], &mut found_map);
    if cfg.softlock_probe_budget > 0 {
        check_softlocks_at(prog, &init, &[], cfg.softlock_probe_budget, &mut found_map);
    }

    let mut steps_executed = 0usize;
    let mut restarts_executed = 0usize;

    while steps_executed < cfg.max_steps && restarts_executed < cfg.max_restarts {
        restarts_executed += 1;

        // 50% start from init, 50% branch from a previously discovered interesting corpus state
        let (mut cur, mut trace) = if corpus.len() > 1 && (splitmix64(&mut rng) & 1) == 1 {
            let idx = (splitmix64(&mut rng) as usize) % corpus.len();
            corpus[idx].clone()
        } else {
            (init.clone(), Vec::new())
        };

        for _ in 0..cfg.max_depth {
            if steps_executed >= cfg.max_steps {
                break;
            }
            let enabled = step_all_enabled(prog, &cur);
            if enabled.is_empty() {
                check_deadlock_at(prog, &cur, &trace, &mut found_map);
                break;
            }

            // Inspect all enabled transitions for runtime errors and transition invariants
            let mut valid_steps = Vec::with_capacity(enabled.len());
            for step in enabled {
                if let Some(viol) = step.violation {
                    if runtime_errors.is_empty() {
                        let mut viol_trace = trace.clone();
                        viol_trace.push(step.label.clone());
                        let (steps, replayed) = format_and_replay(prog, &viol_trace, true);
                        if replayed {
                            runtime_errors.push(PropertyReport {
                                name: "RuntimeContracts".into(),
                                kind: "runtime".into(),
                                verdict: Verdict::Fail,
                                detail: format!(
                                    "Runtime contract violation on '{}': {:?} [found by guided fuzzer]",
                                    prog.format_label(&step.label),
                                    viol
                                ),
                                trace: steps,
                                cycle: Vec::new(),
                                trace_replayed: true,
                            });
                        }
                    }
                    continue;
                }
                let mut cand_trace = trace.clone();
                cand_trace.push(step.label.clone());
                check_transition_invariants(prog, &cur, &step.next_state, &cand_trace, &mut found_map);
                valid_steps.push(step);
            }

            if valid_steps.is_empty() {
                break;
            }

            // Novelty-weighted selection: strongly prefer unseen states & non-Move progress
            let mut total_w = 0u64;
            let weights: Vec<u64> = valid_steps
                .iter()
                .map(|s| {
                    let mut w = if !seen.contains(&s.next_state) { 12 } else { 1 };
                    if !matches!(s.label, TransitionLabel::Move { .. }) {
                        w += 2;
                    }
                    total_w += w;
                    w
                })
                .collect();

            let mut pick_r = splitmix64(&mut rng) % total_w;
            let mut chosen_idx = 0usize;
            for (i, &w) in weights.iter().enumerate() {
                if pick_r < w {
                    chosen_idx = i;
                    break;
                }
                pick_r -= w;
            }

            let chosen = valid_steps.swap_remove(chosen_idx);
            trace.push(chosen.label);
            cur = chosen.next_state;
            steps_executed += 1;

            let is_new = seen.insert(cur.clone());
            if is_new {
                if corpus.len() < MAX_CORPUS {
                    corpus.push((cur.clone(), trace.clone()));
                } else {
                    let slot = (splitmix64(&mut rng) as usize) % MAX_CORPUS;
                    corpus[slot] = (cur.clone(), trace.clone());
                }
            }

            check_state_invariants(prog, &cur, &trace, &mut found_map);
            if cfg.softlock_probe_budget > 0
                && (is_new && steps_executed.is_multiple_of(cfg.softlock_probe_interval.max(1)))
            {
                check_softlocks_at(prog, &cur, &trace, cfg.softlock_probe_budget, &mut found_map);
            }
        }
    }

    // Preserve declaration order for deterministic output
    let mut findings = Vec::new();
    for prop in &prog.properties {
        let pname = prop_name(prop);
        if let Some(rep) = found_map.remove(pname) {
            findings.push(rep);
        }
    }

    FuzzReport {
        steps_executed,
        restarts_executed,
        unique_states_seen: seen.len(),
        seed: cfg.seed,
        runtime_errors,
        findings,
    }
}

fn prop_name(p: &IrProperty) -> &str {
    match p {
        IrProperty::Invariant { name, .. }
        | IrProperty::TransitionInvariant { name, .. }
        | IrProperty::DeadlockFree { name, .. }
        | IrProperty::Reachable { name, .. }
        | IrProperty::NoSoftlock { name, .. }
        | IrProperty::Ctl { name, .. }
        | IrProperty::Temporal { name, .. }
        | IrProperty::MeaningfulChoice { name, .. }
        | IrProperty::ReactionCoverage { name, .. }
        | IrProperty::ProbMin { name, .. }
        | IrProperty::ProbMax { name, .. }
        | IrProperty::ChoiceImpact { name, .. }
        | IrProperty::FailsafeCompletable { name, .. }
        | IrProperty::MissableAfter { name, .. }
        | IrProperty::RestSafe { name, .. }
        | IrProperty::DeadlineFeasible { name, .. }
        | IrProperty::CoReachable { name, .. }
        | IrProperty::MutuallyExclusive { name, .. } => name,
    }
}

/// Runs exhaustive `check_program`; if exploration truncates (`report.truncated`) and
/// `fuzz_cfg` is provided, runs guided fuzzing to upgrade any `BoundedUnknown` property
/// with a `replay_trace`-verified counterexample to `Verdict::Fail` (NEVER to `Verdict::Pass`).
pub fn check_program_with_fuzz(
    prog: &CompiledProgram,
    cfg: CheckConfig,
    fuzz_cfg: Option<FuzzConfig>,
) -> CheckReport {
    let mut report = check_program(prog, cfg);
    if !report.truncated {
        return report;
    }
    let Some(fcfg) = fuzz_cfg else {
        return report;
    };

    let fuzz = fuzz_program(prog, fcfg);
    if report.runtime_errors.is_empty() && !fuzz.runtime_errors.is_empty() {
        report.runtime_errors.extend(fuzz.runtime_errors);
    }

    let mut finding_by_name: HashMap<String, PropertyReport> = fuzz
        .findings
        .into_iter()
        .map(|f| (f.name.clone(), f))
        .collect();

    for prop in &mut report.properties {
        if prop.verdict == Verdict::BoundedUnknown {
            if let Some(fail_rep) = finding_by_name.remove(&prop.name) {
                *prop = fail_rep;
            } else {
                prop.detail.push_str(&format!(
                    " (guided fuzzing: {} steps / {} unique states, 0 counterexamples found — remains unproved)",
                    fuzz.steps_executed, fuzz.unique_states_seen
                ));
            }
        }
    }

    // Fail-closed invariant I-R2: truncated run NEVER becomes overall_pass == true
    report.overall_pass = false;
    report
}
