//! Composable [`HostStateOracle`] trait for coverage-guided Deterministic Simulation Testing
//! (DST), novelty-bucketed timeline forking, and delta-debugging trace shrinking across combined
//! `.jaq` + host-engine state spaces (Issue #6).
//!
//! Hard-Core Contract:
//! - **Bit-Determinism:** Identical `(prog, cfg, oracle)` inputs produce byte-identical
//!   `HostFuzzReport`s, shrunk traces, and witness sets across runs.
//! - **Sound Replay & Shrinking:** Every reported `.jaq` or host finding is independently replayed
//!   via [`replay_combined_trace`] (`report.trace_replayed == true`), and [`shrink_combined_trace`]
//!   never swaps the failing property or emits a non-replayable trace.
//! - **Zero Overhead for Standalone `.jaq`:** [`NoOpOracle`] is a ZST no-op, and standalone
//!   [`crate::fuzz_program`] remains completely uncoupled.

use crate::{FuzzConfig, PropertyReport, TraceStep, Verdict};
use jaquay_ir::{
    CompiledProgram, EvalCtx, IrProperty, RuntimeViolation, StepOutput, TransitionLabel,
    WorldState, eval_bool, step_all_enabled,
};
use serde::{Deserialize, Serialize};
use std::collections::hash_map::DefaultHasher;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::hash::{Hash, Hasher};

/// A single step in an interleaved `.jaq` + host-engine DST trace.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CombinedStep<A> {
    /// Transition executed by JaquayScript's verified operational semantics.
    Jaq(TransitionLabel),
    /// Transition executed by the host subsystem's [`HostStateOracle`].
    Host(A),
}

/// Violation of a host-side `ALWAYS` invariant reported by [`HostStateOracle::check_invariants`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostViolation {
    pub name: String,
    pub detail: String,
}

/// Composable host-engine oracle plugging external runtime subsystems (vitality/HP/Morale,
/// modifier card decks, economies, timers, side-case catalogs) into `jaquay-checker`'s
/// coverage-guided DST fuzzer and delta-debugging trace shrinker.
pub trait HostStateOracle {
    /// Cloneable snapshot of host-side state (supports timeline forking and reset on replay).
    type HostState: Clone;
    /// Comparable host-side action descriptor recorded in combined replay traces.
    type HostAction: Clone + PartialEq + Eq + std::fmt::Debug;

    /// Initial host state synchronized with `prog.initial_state()`.
    fn initial_state(&self, prog: &CompiledProgram, world: &WorldState) -> Self::HostState;

    /// Enumerates all legal host-side actions currently enabled in `(world, host)`.
    fn enabled_actions(
        &self,
        prog: &CompiledProgram,
        world: &WorldState,
        host: &Self::HostState,
    ) -> Vec<Self::HostAction>;

    /// Executes a host-side `action`, mutating `host` (or returning `Err` if not enabled).
    fn apply_host_action(
        &self,
        prog: &CompiledProgram,
        world: &WorldState,
        host: &mut Self::HostState,
        action: &Self::HostAction,
    ) -> Result<(), String>;

    /// Deterministic reaction invoked whenever a `.jaq` transition succeeds (receiving the
    /// pre-transition world state and full [`StepOutput`] including `label` and `emitted_events`).
    fn on_jaq_step(
        &self,
        _prog: &CompiledProgram,
        _pre_world: &WorldState,
        _step: &StepOutput,
        _host: &mut Self::HostState,
    ) {
    }

    /// Evaluates host-side `ALWAYS` invariants on `(world, host)`. An empty Vec means all pass.
    fn check_invariants(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        _host: &Self::HostState,
    ) -> Vec<HostViolation> {
        Vec::new()
    }

    /// Evaluates host-side `SOMETIMES` witness predicates (Antithesis-style reachability tags).
    /// Returns the names of every witness satisfied in `(world, host)`.
    fn check_witnesses(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        _host: &Self::HostState,
    ) -> Vec<String> {
        Vec::new()
    }

    /// Coarse novelty bucket key for `(world, host)` combined with `.jaq` state hashing during
    /// coverage-guided exploration.
    fn novelty_key(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        _host: &Self::HostState,
    ) -> u64 {
        0
    }

    /// Formats a host action for human-readable trace rendering.
    fn format_action(&self, action: &Self::HostAction) -> String {
        format!("{action:?}")
    }

    /// Formats a concise host-state summary appended to [`TraceStep::state_summary`].
    fn format_state(&self, _host: &Self::HostState) -> String {
        String::new()
    }

    /// Optional host-supplied non-negative chance weight override for a `.jaq` transition
    /// (e.g., live game combat/physics/skill-roll probability given `(world, host)`).
    /// Returning `None` falls back to JaquayScript's static `weight` / `prob p/q` / uniform
    /// chance distribution.
    fn chance_weight(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        _host: &Self::HostState,
        _label: &TransitionLabel,
    ) -> Option<f64> {
        None
    }
}

/// Zero-overhead no-op [`HostStateOracle`] for standalone `.jaq` checking.
#[derive(Debug, Default, Clone, Copy)]
pub struct NoOpOracle;

impl HostStateOracle for NoOpOracle {
    type HostState = ();
    type HostAction = ();

    fn initial_state(&self, _prog: &CompiledProgram, _world: &WorldState) {}

    fn enabled_actions(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        _host: &(),
    ) -> Vec<()> {
        Vec::new()
    }

    fn apply_host_action(
        &self,
        _prog: &CompiledProgram,
        _world: &WorldState,
        _host: &mut (),
        _action: &(),
    ) -> Result<(), String> {
        Err("NoOpOracle has no host actions".into())
    }
}

/// Replayable, shrunk finding produced by [`fuzz_program_with_oracle`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HostFinding<A> {
    pub report: PropertyReport,
    /// Shrunk interleaved `.jaq` + host action trace reproducing this exact finding.
    pub trace: Vec<CombinedStep<A>>,
    /// Trace length before delta-debugging shrinking.
    pub original_trace_len: usize,
}

/// Report returned by [`fuzz_program_with_oracle`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HostFuzzReport<A> {
    pub steps_executed: usize,
    pub restarts_executed: usize,
    pub unique_buckets_seen: usize,
    pub seed: u64,
    pub runtime_errors: Vec<HostFinding<A>>,
    pub jaq_findings: Vec<HostFinding<A>>,
    pub host_findings: Vec<HostFinding<A>>,
    /// First shrunk trace reaching each host-declared `SOMETIMES` witness tag.
    pub witnesses_reached: BTreeMap<String, Vec<CombinedStep<A>>>,
}

#[inline]
fn splitmix64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

#[inline]
fn bucket_key<O: HostStateOracle>(
    prog: &CompiledProgram,
    oracle: &O,
    world: &WorldState,
    host: &O::HostState,
) -> (u64, u64) {
    let mut h = DefaultHasher::new();
    world.hash(&mut h);
    (h.finish(), oracle.novelty_key(prog, world, host))
}

/// Result of replaying a combined `.jaq` + host trace.
#[derive(Debug, Clone)]
pub struct CombinedReplayResult<H> {
    pub pre_world: WorldState,
    pub world: WorldState,
    pub host: H,
    pub violation: Option<RuntimeViolation>,
    pub steps: Vec<TraceStep>,
}

fn format_combined_state<O: HostStateOracle>(
    prog: &CompiledProgram,
    oracle: &O,
    world: &WorldState,
    host: &O::HostState,
) -> String {
    let w = prog.format_state(world);
    let h = oracle.format_state(host);
    if h.is_empty() {
        w
    } else if w.is_empty() {
        h
    } else {
        format!("{w} | host: {h}")
    }
}

/// Independently replays an interleaved `.jaq` + host trace from initial state, verifying every
/// `.jaq` transition via `step_all_enabled`, every host transition via `apply_host_action`, and
/// every `on_jaq_step` callback in exact order.
pub fn replay_combined_trace<O: HostStateOracle>(
    prog: &CompiledProgram,
    oracle: &O,
    trace: &[CombinedStep<O::HostAction>],
) -> Result<CombinedReplayResult<O::HostState>, String> {
    let mut world = prog.initial_state();
    let mut pre_world = world.clone();
    let mut host = oracle.initial_state(prog, &world);
    let mut steps = Vec::with_capacity(trace.len() + 1);
    steps.push(TraceStep {
        action: "<init>".into(),
        state_summary: format_combined_state(prog, oracle, &world, &host),
    });

    for (idx, item) in trace.iter().enumerate() {
        match item {
            CombinedStep::Jaq(lbl) => {
                let enabled = step_all_enabled(prog, &world);
                let matched = enabled
                    .into_iter()
                    .find(|s| &s.label == lbl)
                    .ok_or_else(|| {
                        format!(
                            "combined replay failed at step {idx}: .jaq transition '{}' not enabled",
                            prog.format_label(lbl)
                        )
                    })?;
                pre_world = world;
                world = matched.next_state.clone();
                if matched.violation.is_some() {
                    steps.push(TraceStep {
                        action: prog.format_label(lbl),
                        state_summary: format_combined_state(prog, oracle, &world, &host),
                    });
                    return Ok(CombinedReplayResult {
                        pre_world,
                        world,
                        host,
                        violation: matched.violation,
                        steps,
                    });
                }
                oracle.on_jaq_step(prog, &pre_world, &matched, &mut host);
                steps.push(TraceStep {
                    action: prog.format_label(lbl),
                    state_summary: format_combined_state(prog, oracle, &world, &host),
                });
            }
            CombinedStep::Host(act) => {
                let legal = oracle.enabled_actions(prog, &world, &host);
                if !legal.contains(act) {
                    return Err(format!(
                        "combined replay failed at step {idx}: host action '{}' not enabled",
                        oracle.format_action(act)
                    ));
                }
                oracle
                    .apply_host_action(prog, &world, &mut host, act)
                    .map_err(|e| format!("combined replay failed at step {idx}: {e}"))?;
                pre_world = world.clone();
                steps.push(TraceStep {
                    action: format!("[host] {}", oracle.format_action(act)),
                    state_summary: format_combined_state(prog, oracle, &world, &host),
                });
            }
        }
    }

    Ok(CombinedReplayResult {
        pre_world,
        world,
        host,
        violation: None,
        steps,
    })
}

/// Deterministic delta-debugging (`ddmin`) + prefix-truncation trace shrinker over interleaved
/// `.jaq` + host traces.
///
/// Guarantees:
/// - `shrunk.len() <= trace.len()`
/// - `replay_combined_trace(prog, oracle, &shrunk)` succeeds and satisfies `reproduces`
///   (anchored to the exact failing property so shrinking can never swap bugs).
pub fn shrink_combined_trace<O, F>(
    prog: &CompiledProgram,
    oracle: &O,
    trace: &[CombinedStep<O::HostAction>],
    mut reproduces: F,
) -> Vec<CombinedStep<O::HostAction>>
where
    O: HostStateOracle,
    F: FnMut(&CombinedReplayResult<O::HostState>, &[CombinedStep<O::HostAction>]) -> bool,
{
    let mut best = trace.to_vec();
    if best.is_empty() {
        return best;
    }

    // Check empty trace first (initial-state violation)
    if let Ok(res) = replay_combined_trace(prog, oracle, &[])
        && reproduces(&res, &[])
    {
        return Vec::new();
    }

    // Phase 1: Binary prefix search — find shortest prefix that already fails (if any)
    let mut lo = 1usize;
    let mut hi = best.len();
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if let Ok(res) = replay_combined_trace(prog, oracle, &best[..mid])
            && reproduces(&res, &best[..mid])
        {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if hi < best.len() {
        best.truncate(hi);
    }

    // Phase 2: Zeller delta-debugging (chunk deletion with halving granularity down to 1)
    let mut gran = best.len() / 2;
    while gran >= 1 {
        let mut changed = false;
        let mut start = 0usize;
        while start < best.len() {
            let end = (start + gran).min(best.len());
            let mut cand = Vec::with_capacity(best.len() - (end - start));
            cand.extend_from_slice(&best[..start]);
            cand.extend_from_slice(&best[end..]);
            if let Ok(res) = replay_combined_trace(prog, oracle, &cand)
                && reproduces(&res, &cand)
            {
                best = cand;
                changed = true;
                // Keep `start` at same index since remaining elements shifted left
            } else {
                start += gran;
            }
        }
        if !changed {
            gran /= 2;
        } else {
            gran = gran.min(best.len() / 2);
        }
    }

    // Phase 3: Sliding-window (stride-1) excision for small round-trips / odd-aligned loops
    // (e.g., `Move(A->B), Move(B->A)` starting at an odd index missed by aligned ddmin chunks).
    loop {
        let mut improved = false;
        for win in [4usize, 3, 2, 1] {
            if best.len() <= win {
                continue;
            }
            let mut start = 0usize;
            while start + win <= best.len() {
                let mut cand = Vec::with_capacity(best.len() - win);
                cand.extend_from_slice(&best[..start]);
                cand.extend_from_slice(&best[start + win..]);
                if let Ok(res) = replay_combined_trace(prog, oracle, &cand)
                    && reproduces(&res, &cand)
                {
                    best = cand;
                    improved = true;
                } else {
                    start += 1;
                }
            }
        }
        if !improved {
            break;
        }
    }

    best
}

fn record_host_invariants<O: HostStateOracle>(
    prog: &CompiledProgram,
    oracle: &O,
    world: &WorldState,
    host: &O::HostState,
    trace: &[CombinedStep<O::HostAction>],
    found: &mut BTreeMap<String, HostFinding<O::HostAction>>,
) {
    for viol in oracle.check_invariants(prog, world, host) {
        if found.contains_key(&viol.name) {
            continue;
        }
        let target_name = viol.name.clone();
        let shrunk = shrink_combined_trace(prog, oracle, trace, |res, _| {
            res.violation.is_none()
                && oracle
                    .check_invariants(prog, &res.world, &res.host)
                    .iter()
                    .any(|v| v.name == target_name)
        });
        if let Ok(replayed) = replay_combined_trace(prog, oracle, &shrunk) {
            let detail = oracle
                .check_invariants(prog, &replayed.world, &replayed.host)
                .into_iter()
                .find(|v| v.name == target_name)
                .map(|v| v.detail)
                .unwrap_or(viol.detail);
            found.insert(
                target_name.clone(),
                HostFinding {
                    report: PropertyReport {
                        name: target_name,
                        kind: "host_invariant".into(),
                        verdict: Verdict::Fail,
                        detail: format!(
                            "{detail} [found by HostStateOracle DST; shrunk {} -> {} step(s)]",
                            trace.len(),
                            shrunk.len()
                        ),
                        trace: replayed.steps,
                        cycle: Vec::new(),
                        trace_replayed: true,
                    },
                    trace: shrunk,
                    original_trace_len: trace.len(),
                },
            );
        }
    }
}

fn record_jaq_state_invariants<O: HostStateOracle>(
    prog: &CompiledProgram,
    oracle: &O,
    world: &WorldState,
    trace: &[CombinedStep<O::HostAction>],
    found: &mut HashMap<String, HostFinding<O::HostAction>>,
) {
    for prop in &prog.properties {
        if let IrProperty::Invariant { name, expr } = prop {
            if found.contains_key(name) {
                continue;
            }
            if let Ok(false) = eval_bool(expr, EvalCtx::new(prog, world)) {
                let shrunk = shrink_combined_trace(prog, oracle, trace, |res, _| {
                    res.violation.is_none()
                        && eval_bool(expr, EvalCtx::new(prog, &res.world)) == Ok(false)
                });
                if let Ok(replayed) = replay_combined_trace(prog, oracle, &shrunk) {
                    found.insert(
                        name.clone(),
                        HostFinding {
                            report: PropertyReport {
                                name: name.clone(),
                                kind: "invariant".into(),
                                verdict: Verdict::Fail,
                                detail: format!(
                                    "invariant violated in state ({}) [found by HostStateOracle DST; shrunk {} -> {} step(s)]",
                                    prog.format_state(&replayed.world),
                                    trace.len(),
                                    shrunk.len()
                                ),
                                trace: replayed.steps,
                                cycle: Vec::new(),
                                trace_replayed: true,
                            },
                            trace: shrunk,
                            original_trace_len: trace.len(),
                        },
                    );
                }
            }
        }
    }
}

fn record_jaq_transition_invariants<O: HostStateOracle>(
    prog: &CompiledProgram,
    oracle: &O,
    pre: &WorldState,
    post: &WorldState,
    trace: &[CombinedStep<O::HostAction>],
    found: &mut HashMap<String, HostFinding<O::HostAction>>,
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
                let shrunk = shrink_combined_trace(prog, oracle, trace, |res, cand| {
                    if res.violation.is_some()
                        || !matches!(cand.last(), Some(CombinedStep::Jaq(_)))
                    {
                        return false;
                    }
                    let c = EvalCtx {
                        prog,
                        state: &res.pre_world,
                        post_state: Some(&res.world),
                        old_vars: None,
                        quant_bindings: &[],
                        locals: &[],
                    };
                    eval_bool(expr, c) == Ok(false)
                });
                if let Ok(replayed) = replay_combined_trace(prog, oracle, &shrunk) {
                    found.insert(
                        name.clone(),
                        HostFinding {
                            report: PropertyReport {
                                name: name.clone(),
                                kind: "transition_invariant".into(),
                                verdict: Verdict::Fail,
                                detail: format!(
                                    "transition invariant violated [found by HostStateOracle DST; shrunk {} -> {} step(s)]",
                                    trace.len(),
                                    shrunk.len()
                                ),
                                trace: replayed.steps,
                                cycle: Vec::new(),
                                trace_replayed: true,
                            },
                            trace: shrunk,
                            original_trace_len: trace.len(),
                        },
                    );
                }
            }
        }
    }
}

fn record_jaq_deadlocks<O: HostStateOracle>(
    prog: &CompiledProgram,
    oracle: &O,
    world: &WorldState,
    trace: &[CombinedStep<O::HostAction>],
    found: &mut HashMap<String, HostFinding<O::HostAction>>,
) {
    for prop in &prog.properties {
        if let IrProperty::DeadlockFree { name, unless } = prop {
            if found.contains_key(name) {
                continue;
            }
            let allowed_terminal = match unless {
                Some(u) => eval_bool(u, EvalCtx::new(prog, world)).unwrap_or(false),
                None => false,
            };
            if !allowed_terminal {
                let shrunk = shrink_combined_trace(prog, oracle, trace, |res, _| {
                    res.violation.is_none()
                        && step_all_enabled(prog, &res.world).is_empty()
                        && !match unless {
                            Some(u) => eval_bool(u, EvalCtx::new(prog, &res.world)).unwrap_or(false),
                            None => false,
                        }
                });
                if let Ok(replayed) = replay_combined_trace(prog, oracle, &shrunk) {
                    found.insert(
                        name.clone(),
                        HostFinding {
                            report: PropertyReport {
                                name: name.clone(),
                                kind: "deadlock_free".into(),
                                verdict: Verdict::Fail,
                                detail: format!(
                                    "deadlock reached in state ({}) [found by HostStateOracle DST; shrunk {} -> {} step(s)]",
                                    prog.format_state(&replayed.world),
                                    trace.len(),
                                    shrunk.len()
                                ),
                                trace: replayed.steps,
                                cycle: Vec::new(),
                                trace_replayed: true,
                            },
                            trace: shrunk,
                            original_trace_len: trace.len(),
                        },
                    );
                }
            }
        }
    }
}

fn record_witnesses<O: HostStateOracle>(
    prog: &CompiledProgram,
    oracle: &O,
    world: &WorldState,
    host: &O::HostState,
    trace: &[CombinedStep<O::HostAction>],
    witnesses: &mut BTreeMap<String, Vec<CombinedStep<O::HostAction>>>,
) {
    for tag in oracle.check_witnesses(prog, world, host) {
        if witnesses.contains_key(&tag) {
            continue;
        }
        let target = tag.clone();
        let shrunk = shrink_combined_trace(prog, oracle, trace, |res, _| {
            res.violation.is_none()
                && oracle
                    .check_witnesses(prog, &res.world, &res.host)
                    .iter()
                    .any(|t| t == &target)
        });
        witnesses.insert(tag, shrunk);
    }
}

/// Runs bit-deterministic, novelty-guided DST fuzzing and delta-debugging trace shrinking over the
/// product of `prog` and `oracle`.
pub fn fuzz_program_with_oracle<O: HostStateOracle>(
    prog: &CompiledProgram,
    cfg: FuzzConfig,
    oracle: &O,
) -> HostFuzzReport<O::HostAction> {
    let mut rng = cfg.seed;
    let init_world = prog.initial_state();
    let init_host = oracle.initial_state(prog, &init_world);

    let mut seen: HashSet<(u64, u64)> = HashSet::new();
    seen.insert(bucket_key(prog, oracle, &init_world, &init_host));

    type CorpusEntry<H, A> = (WorldState, H, Vec<CombinedStep<A>>);
    let mut corpus: Vec<CorpusEntry<O::HostState, O::HostAction>> =
        vec![(init_world.clone(), init_host.clone(), Vec::new())];
    const MAX_CORPUS: usize = 512;

    let mut runtime_errors: Vec<HostFinding<O::HostAction>> = Vec::new();
    let mut jaq_map: HashMap<String, HostFinding<O::HostAction>> = HashMap::new();
    let mut host_map: BTreeMap<String, HostFinding<O::HostAction>> = BTreeMap::new();
    let mut witnesses: BTreeMap<String, Vec<CombinedStep<O::HostAction>>> = BTreeMap::new();

    // Check initial state
    record_jaq_state_invariants(prog, oracle, &init_world, &[], &mut jaq_map);
    record_host_invariants(prog, oracle, &init_world, &init_host, &[], &mut host_map);
    record_witnesses(prog, oracle, &init_world, &init_host, &[], &mut witnesses);

    let mut steps_executed = 0usize;
    let mut restarts_executed = 0usize;

    enum Cand<A> {
        Jaq(Box<StepOutput>),
        Host(A),
    }

    while steps_executed < cfg.max_steps && restarts_executed < cfg.max_restarts {
        restarts_executed += 1;

        // 50% start from init, 50% fork from an interesting novelty-bucketed corpus timeline
        let (mut cur_world, mut cur_host, mut trace) =
            if corpus.len() > 1 && (splitmix64(&mut rng) & 1) == 1 {
                let idx = (splitmix64(&mut rng) as usize) % corpus.len();
                corpus[idx].clone()
            } else {
                (init_world.clone(), init_host.clone(), Vec::new())
            };

        for _ in 0..cfg.max_depth {
            if steps_executed >= cfg.max_steps {
                break;
            }
            let jaq_steps = step_all_enabled(prog, &cur_world);
            if jaq_steps.is_empty() {
                record_jaq_deadlocks(prog, oracle, &cur_world, &trace, &mut jaq_map);
            }

            let mut cands: Vec<Cand<O::HostAction>> = Vec::with_capacity(jaq_steps.len() + 4);
            for step in jaq_steps {
                if let Some(viol) = step.violation {
                    if runtime_errors.is_empty() {
                        let mut viol_trace = trace.clone();
                        viol_trace.push(CombinedStep::Jaq(step.label.clone()));
                        let shrunk = shrink_combined_trace(prog, oracle, &viol_trace, |res, _| {
                            res.violation.is_some()
                        });
                        if let Ok(replayed) = replay_combined_trace(prog, oracle, &shrunk)
                            && replayed.violation.is_some()
                        {
                            runtime_errors.push(HostFinding {
                                report: PropertyReport {
                                    name: "RuntimeContracts".into(),
                                    kind: "runtime".into(),
                                    verdict: Verdict::Fail,
                                    detail: format!(
                                        "Runtime contract violation on '{}': {:?} [found by HostStateOracle DST; shrunk {} -> {} step(s)]",
                                        prog.format_label(&step.label),
                                        viol,
                                        viol_trace.len(),
                                        shrunk.len()
                                    ),
                                    trace: replayed.steps,
                                    cycle: Vec::new(),
                                    trace_replayed: true,
                                },
                                trace: shrunk,
                                original_trace_len: viol_trace.len(),
                            });
                        }
                    }
                    continue;
                }
                let mut cand_trace = trace.clone();
                cand_trace.push(CombinedStep::Jaq(step.label.clone()));
                record_jaq_transition_invariants(
                    prog,
                    oracle,
                    &cur_world,
                    &step.next_state,
                    &cand_trace,
                    &mut jaq_map,
                );
                cands.push(Cand::Jaq(Box::new(step)));
            }

            for ha in oracle.enabled_actions(prog, &cur_world, &cur_host) {
                cands.push(Cand::Host(ha));
            }

            if cands.is_empty() {
                break;
            }

            // Novelty-weighted selection across interleaved .jaq and host transitions
            let mut total_w = 0u64;
            let weights: Vec<u64> = cands
                .iter()
                .map(|c| {
                    let w = match c {
                        Cand::Jaq(s) => {
                            let mut h_preview = cur_host.clone();
                            oracle.on_jaq_step(prog, &cur_world, s, &mut h_preview);
                            let key = bucket_key(prog, oracle, &s.next_state, &h_preview);
                            let mut w = if !seen.contains(&key) { 12 } else { 1 };
                            if !matches!(s.label, TransitionLabel::Move { .. }) {
                                w += 2;
                            }
                            w
                        }
                        Cand::Host(act) => {
                            let mut h_preview = cur_host.clone();
                            if oracle
                                .apply_host_action(prog, &cur_world, &mut h_preview, act)
                                .is_ok()
                            {
                                let key = bucket_key(prog, oracle, &cur_world, &h_preview);
                                if !seen.contains(&key) { 12 } else { 2 }
                            } else {
                                1
                            }
                        }
                    };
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

            match cands.swap_remove(chosen_idx) {
                Cand::Jaq(step) => {
                    let pre = cur_world;
                    cur_world = step.next_state.clone();
                    oracle.on_jaq_step(prog, &pre, &step, &mut cur_host);
                    trace.push(CombinedStep::Jaq(step.label));
                }
                Cand::Host(act) => {
                    if oracle
                        .apply_host_action(prog, &cur_world, &mut cur_host, &act)
                        .is_err()
                    {
                        continue;
                    }
                    trace.push(CombinedStep::Host(act));
                }
            }
            steps_executed += 1;

            let bkey = bucket_key(prog, oracle, &cur_world, &cur_host);
            if seen.insert(bkey) {
                if corpus.len() < MAX_CORPUS {
                    corpus.push((cur_world.clone(), cur_host.clone(), trace.clone()));
                } else {
                    let slot = (splitmix64(&mut rng) as usize) % MAX_CORPUS;
                    corpus[slot] = (cur_world.clone(), cur_host.clone(), trace.clone());
                }
            }

            record_jaq_state_invariants(prog, oracle, &cur_world, &trace, &mut jaq_map);
            record_host_invariants(prog, oracle, &cur_world, &cur_host, &trace, &mut host_map);
            record_witnesses(prog, oracle, &cur_world, &cur_host, &trace, &mut witnesses);
        }
    }

    let mut jaq_findings = Vec::new();
    for prop in &prog.properties {
        let pname = match prop {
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
            | IrProperty::MutuallyExclusive { name, .. } => name.as_str(),
        };
        if let Some(f) = jaq_map.remove(pname) {
            jaq_findings.push(f);
        }
    }

    HostFuzzReport {
        steps_executed,
        restarts_executed,
        unique_buckets_seen: seen.len(),
        seed: cfg.seed,
        runtime_errors,
        jaq_findings,
        host_findings: host_map.into_values().collect(),
        witnesses_reached: witnesses,
    }
}
