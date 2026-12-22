mod audit;
pub mod bdd;
pub mod cert;
pub mod compose;
mod explicit;
pub mod export;
pub mod investigate;
mod prob;
mod shared;
pub mod slice;

pub use audit::{
    blindspots, budget, builds, clocks, consequence, economy, failsafe, matrix, phases, runs, tags,
    topology,
};
pub use explicit::{astar, braid, fuzz, ltl_gba, por, symmetry};
pub use prob::{host_oracle, smc, stats};

pub use astar::{AStarConfig, AStarSearchResult, check_program_guided, search_goal_astar};
pub use bdd::{SymbolicConfig, SymbolicError, SymbolicReport};

/// Runs exact symbolic ROBBD verification on `prog`.
pub fn check_program_symbolic(
    prog: &jaquay_ir::CompiledProgram,
    cfg: SymbolicConfig,
) -> Result<SymbolicReport, SymbolicError> {
    bdd::check_program_symbolic_with(prog, cfg, |spec| {
        failsafe::check_failsafe_symbolic(prog, spec, cfg).0
    })
}
pub use blindspots::{
    AbsorbedTuple, BlindspotConfig, BlindspotReport, InterjectionBlindspot, NodeBlindspot,
    RegionBlindspot, SurprisingCombo, UnusedVarFinding, WildcardTableAudit, audit_blindspots,
};
pub use braid::ConvergenceAudit;
pub use budget::{
    AxisBand, AxisCellReport, AxisPlaneReport, BudgetConfig, BudgetReport, CounterBudgetAudit,
    DecayResetFinding, SpreadStarvationTrap, ThresholdAudit, ThresholdDirection, ThresholdStatus,
    audit_budget,
};
pub use builds::{
    BuildAuditConfig, BuildAuditReport, BuildChainResult, BuildCoverageVerdict, BuildEndingStatus,
    BuildProfileReport, ChainAggregateSummary, ChainVerdict, EndingParityGap,
    PassiveCoverageSummary, audit_builds_explicit, audit_builds_symbolic,
};
pub use cert::{
    BundleVerifyReport, CertFairClause, CertVerifyResult, Certificate, CertificateBundle,
    DeadlockFreeCert, DeadlockFreeRefutationCert, DeadlockStemRefutationCert, ExactMdp,
    ExactMdpAction, FairLassoRefutationCert, ForwardAbsorptionCert, MdpOptMode, MdpSiviCert,
    MdpSiviRefutationCert, NoSoftlockCert, NoSoftlockRefutationCert, OmittedProperty, Rat, RatEdge,
    SafetyCert, SafetyRefutationCert, ThresholdOp, ThresholdSpec, build_forward_absorption_cert,
    build_mdp_sivi_cert, build_no_softlock_cert, build_safety_or_refutation_cert,
    default_lean_oracle_path, emit_blindspots_certificates, emit_check_certificates,
    emit_stats_certificates, verify_bundle_lean, verify_bundle_rust, verify_certificate_rust,
};
pub use clocks::{
    ClockAuditReport, ClockSummary, DeadlineSlackEntry, ScheduleCollision, audit_clocks_explicit,
    audit_clocks_symbolic,
};
pub use compose::{CompositionalReport, ZoneCheckReport, ZoneLinkReport, check_zones};
pub use consequence::{
    ArmEffectProfile, ConsequenceDepthEntry, ConsequenceKind, EmitCollapseAudit,
};
pub use economy::{
    ArbitrageCycleFinding, DisposableKeyItemFinding, EconomyConfig, EconomyOverrides,
    EconomyReport, LoadoutAudit, LoadoutGateCoverage, ResourceDelta, SpendSoftlockFinding,
    SpendSoftlockKind, audit_economy,
};
pub use export::{
    CubeConstraint, CubeExportConfig, CubeExportReport, DisjointCube, QuotientExportConfig,
    QuotientExportReport, ReactionQuotientClass, SmcClassMass, export_cubes_explicit,
    export_cubes_symbolic, export_quotient_explicit, export_quotient_symbolic, format_cube_label,
    format_cubes_text, format_quotient_ndjson,
};
pub use failsafe::{
    ActorFailsafeFinding, FailsafeActorStatus, FailsafeAuditReport, FailsafePropertyAudit,
    FailsafeSpec, audit_failsafes_explicit, audit_failsafes_symbolic, build_adversarial_program,
    build_failsafe_ctl, check_failsafe_explicit, check_failsafe_symbolic,
    extract_no_softlock_goal,
};
pub use fuzz::{FuzzConfig, FuzzReport, check_program_with_fuzz, fuzz_program};
pub use host_oracle::{
    CombinedReplayResult, CombinedStep, HostFinding, HostFuzzReport, HostStateOracle,
    HostViolation, NoOpOracle, fuzz_program_with_oracle, replay_combined_trace,
    shrink_combined_trace,
};
pub use investigate::{
    FailureClass, FailureForwardAudit, GateRedundancyAudit, InvestigateConfig,
    InvestigateOverrides, InvestigateReport, OrphanClueFinding, PrematureConsumptionFinding,
    RespawnAudit, audit_investigate,
};
pub use matrix::{
    MatrixEntry, ReactionMatrixReport, compute_reaction_matrix_explicit,
    compute_reaction_matrix_symbolic,
};
pub use phases::{
    MissableCtlFormulas, PhaseAuditReport, PhaseBandStats, PhaseBoundaryDelta, PhaseMutationAudit,
    UnannotatedLockout, audit_phases_explicit, audit_phases_symbolic, build_missable_ctl_formulas,
    compute_phase_mutations_on_graph,
};
pub use runs::{
    ConflictEdge, PairCoReachability, PlaythroughWitness, RunsConfig, RunsReport, TargetSummary,
    audit_runs,
};
pub use slice::{
    SliceAbstractionReceipt, SliceError, SlicePropertyReport, SliceReport, build_abstract_program,
    check_all_slices, check_program_slice, check_program_with_abstract_vars,
};
pub use smc::{
    BettingEProcess, ConfidenceSequence, SmcConfig, SmcEstimate, SmcMatchArmMass, SmcOutcomeMass,
    SmcPropertyResult, SmcReport, SmcVerdict, TestDirection, smc_program, smc_program_with_oracle,
};
pub use stats::{
    ChoiceImpactAudit, InterjectionMass, MatchArmMass, MdpAction, MdpModel, OutcomeMass,
    PlayerActionKey, PolicyKind, ProbInterval, StatsConfig, StatsReport, TargetProbSummary,
    analyze_program_stats,
};
pub use tags::{
    TagAuditEntry, TagInterjectionReaction, TagNodeReaction, TagPairCooccurrence, TagReactionKind,
    TagsConfig, TagsReport, audit_tags,
};
pub use topology::{
    EntryVectorMetric, PhaseNavDelta, RegionHubMetric, ShortcutCompressionMetric, SpatialVarDelta,
    TopologyLintFinding, TopologyLintReport, TopologyLintSeverity, TopologySignature,
    ZoneDiversityReport, ZoneSimilarityPair, ZoneTopologySummary, lint_navmap_topology,
    lint_navmap_topology_on_graph, lint_zone_diversity,
};

use jaquay_ir::{
    BitSet256, CompiledProgram, DialogueInstr, EvalCtx, IrActionStmt, IrExpr, IrProperty,
    RuntimeViolation, StepCoverage, TransitionLabel, WorldState, enter_dialogue_for_checker,
    eval_bool, eval_bool_with_nav, expr_uses_nav, open_nav_adjacency, replay_trace_from,
    step_all_enabled, step_all_enabled_for_checker, step_preconditions_use_nav,
};
pub(crate) use explicit::ctl::{self, check_ctl};
pub(crate) use explicit::ltl::{self, check_temporal};
use jaquay_lang::BinaryOp;
use serde::{Deserialize, Serialize};
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet, VecDeque};

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct CheckConfig {
    /// Fail-closed exploration cap (Hard-Core Invariant I5).
    pub max_states: usize,
}

impl Default for CheckConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
        }
    }
}

#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
pub struct CheckOptions {
    pub max_states: usize,
    /// Enable exact orbit canonicalization for `symmetric enum` types (default: true).
    pub use_symmetry: bool,
    /// Enable sound C0–C3 + Gerth branching-safe ample-set POR (default: false).
    pub use_por: bool,
}

impl Default for CheckOptions {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            use_symmetry: true,
            use_por: false,
        }
    }
}

impl From<CheckConfig> for CheckOptions {
    fn from(c: CheckConfig) -> Self {
        Self {
            max_states: c.max_states,
            use_symmetry: true,
            use_por: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verdict {
    Pass,
    Fail,
    /// Exploration hit `max_states`; universal checks fail closed (I5).
    BoundedUnknown,
    /// Property is not preserved by over-approximate slicing or references an abstracted variable.
    UnsupportedInSlice,
    /// Property requires an engine feature not supported in symbolic ROBDD mode (e.g. Fair-LTL).
    UnsupportedInSymbolic,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceStep {
    pub action: String,
    pub state_summary: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PropertyReport {
    pub name: String,
    pub kind: String,
    pub verdict: Verdict,
    pub detail: String,
    /// Witness trace (for `reachable`) or counterexample stem trace (for failures).
    pub trace: Vec<TraceStep>,
    /// Optional cycle suffix for LTL/fairness lasso counterexamples.
    pub cycle: Vec<TraceStep>,
    /// Hard-Core Invariant I5: confirms every counterexample/witness replayed cleanly through `jaquay-ir`.
    pub trace_replayed: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckReport {
    pub states_explored: usize,
    pub transitions_explored: usize,
    pub truncated: bool,
    pub max_states: usize,
    pub assumptions: Vec<String>,
    pub runtime_errors: Vec<PropertyReport>,
    pub properties: Vec<PropertyReport>,
    pub overall_pass: bool,
    /// Dialogue nodes never visited in any explored state (dead dialogue diagnostic; does not
    /// affect `overall_pass`). Under truncation this is "not reached within the state budget".
    #[serde(default)]
    pub unreachable_nodes: Vec<String>,
    /// Declared actions or host-action/nondet branches (`Action` or `Action::Branch`) that never
    /// fire in any explored state (dead-action diagnostic; does not affect `overall_pass`).
    #[serde(default)]
    pub unreachable_actions: Vec<String>,
    /// Declared Yarn `->` dialogue choices (`Node -> Choice label`) that are never enabled in any
    /// explored state (dead-choice diagnostic; does not affect `overall_pass`).
    #[serde(default)]
    pub unreachable_choices: Vec<String>,
    /// Declared reaction `match` arms (`table :: pattern`) that never fire in any explored state
    /// (dead-arm diagnostic; does not affect `overall_pass`).
    #[serde(default)]
    pub unreachable_match_arms: Vec<String>,
    /// Declared companion interjection hooks (`Node :: Actor`) that never fire in any explored
    /// state (dead-interjection diagnostic; does not affect `overall_pass`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unreachable_interjections: Vec<String>,
    /// Per-convergence-event braided outcome audits (`meaningful_choice` / `reaction_coverage`).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub convergence_audits: Vec<ConvergenceAudit>,
}

pub struct StateGraph {
    pub states: Vec<WorldState>,
    pub state_ids: HashMap<WorldState, usize>,
    pub edges: Vec<Vec<(TransitionLabel, usize)>>,
    pub preds: Vec<Vec<usize>>,
    pub parent: Vec<Option<(usize, TransitionLabel)>>,
    /// Per-state symmetry canonicalization permutations applied on the parent edge (for concrete trace lifting).
    pub parent_perms: Vec<Vec<symmetry::EnumPerm>>,
    pub runtime_violations: Vec<(usize, TransitionLabel, RuntimeViolation)>,
    pub truncated: bool,
    /// Number of entry root states (states `0..num_roots`); `1` for standard single-init checks.
    pub num_roots: usize,
}

impl StateGraph {
    pub fn explore(prog: &CompiledProgram, cfg: CheckConfig) -> Self {
        Self::explore_inner(prog, cfg).0
    }

    pub fn explore_with_options(prog: &CompiledProgram, opts: CheckOptions) -> Self {
        Self::explore_with_options_inner(prog, prog.initial_states(), opts).0
    }

    fn explore_inner(
        prog: &CompiledProgram,
        cfg: CheckConfig,
    ) -> (Self, StepCoverage) {
        Self::explore_with_options_inner(prog, prog.initial_states(), CheckOptions::from(cfg))
    }

    pub(crate) fn explore_with_options_inner(
        prog: &CompiledProgram,
        roots: Vec<WorldState>,
        opts: CheckOptions,
    ) -> (Self, StepCoverage) {
        let do_sym = opts.use_symmetry && symmetry::has_symmetric_enums(prog);
        let init_cap = 256usize.min(opts.max_states).max(roots.len());
        let mut states = Vec::with_capacity(init_cap);
        let mut state_ids = HashMap::with_capacity(init_cap);
        let mut edges = Vec::with_capacity(init_cap);
        let mut preds = Vec::with_capacity(init_cap);
        let mut parent = Vec::with_capacity(init_cap);
        let mut parent_perms = Vec::with_capacity(init_cap);
        let mut truncated = false;
        let mut coverage = StepCoverage::default();

        for r in roots {
            let (canon_r, _) = if do_sym {
                symmetry::canonicalize_state(prog, &r)
            } else {
                (r, Vec::new())
            };
            if state_ids.contains_key(&canon_r) {
                continue;
            }
            if states.len() >= opts.max_states {
                truncated = true;
                break;
            }
            let id = states.len();
            coverage.nodes_visited |= canon_r.visited_nodes;
            states.push(canon_r.clone());
            state_ids.insert(canon_r, id);
            edges.push(Vec::new());
            preds.push(Vec::new());
            parent.push(None);
            parent_perms.push(Vec::new());
        }
        let num_roots = states.len();
        let mut runtime_violations = Vec::new();
        let mut steps_buf = Vec::with_capacity(16);
        let full_nav = step_preconditions_use_nav(prog);

        if opts.use_por {
            // Iterative DFS enforcing Peled's C0-C3 (cycle-closing via `on_stack`) + Gerth C_branch.
            let por_profile = por::PorProfile::analyze(prog);
            let mut on_stack = vec![false; states.len()];
            let mut expanded = vec![false; states.len()];
            type DfsFrame = (usize, Vec<(TransitionLabel, usize)>, usize);
            let mut dfs_stack: Vec<DfsFrame> = Vec::new();

            for root in 0..num_roots {
                if expanded[root] {
                    continue;
                }
                expanded[root] = true;
                on_stack[root] = true;
                dfs_stack.push((root, Vec::new(), 0));

                while let Some(top) = dfs_stack.last_mut() {
                    let sid = top.0;
                    if top.1.is_empty() && top.2 == 0 {
                        step_all_enabled_for_checker(
                            prog,
                            &states[sid],
                            full_nav,
                            &mut coverage,
                            &mut steps_buf,
                        );
                        let has_viol = steps_buf.iter().any(|s| s.violation.is_some());

                        // Check if a singleton ample step satisfies C1 + C2 + C3 (not on DFS stack)
                        let mut chosen_single: Option<usize> = None;
                        if !has_viol && steps_buf.len() > 1 {
                            let enabled_labels: Vec<&TransitionLabel> =
                                steps_buf.iter().map(|s| &s.label).collect();
                            for (idx, step) in steps_buf.iter().enumerate() {
                                if !por_profile
                                    .is_ample_candidate_in_state(&step.label, &enabled_labels)
                                {
                                    continue;
                                }
                                let next_key = if do_sym {
                                    symmetry::canonicalize_state(prog, &step.next_state).0
                                } else {
                                    step.next_state.clone()
                                };
                                let closes_cycle = match state_ids.get(&next_key) {
                                    Some(&existing_id) => {
                                        existing_id == sid || on_stack[existing_id]
                                    }
                                    None => false,
                                };
                                if !closes_cycle {
                                    chosen_single = Some(idx);
                                    break;
                                }
                            }
                        }

                        let mut to_visit = Vec::new();
                        let mut process_step = |step: jaquay_ir::StepOutput| {
                            if let Some(viol) = step.violation {
                                runtime_violations.push((sid, step.label, viol));
                                return;
                            }
                            let (next_state, perms) = if do_sym {
                                symmetry::canonicalize_state(prog, &step.next_state)
                            } else {
                                (step.next_state, Vec::new())
                            };
                            let next_id = match state_ids.entry(next_state) {
                                Entry::Occupied(occ) => *occ.get(),
                                Entry::Vacant(vac) => {
                                    if states.len() >= opts.max_states {
                                        truncated = true;
                                        return;
                                    }
                                    let id = states.len();
                                    states.push(vac.key().clone());
                                    vac.insert(id);
                                    edges.push(Vec::new());
                                    preds.push(Vec::new());
                                    parent.push(Some((sid, step.label.clone())));
                                    parent_perms.push(perms);
                                    on_stack.push(false);
                                    expanded.push(false);
                                    id
                                }
                            };
                            edges[sid].push((step.label.clone(), next_id));
                            preds[next_id].push(sid);
                            to_visit.push((step.label, next_id));
                        };

                        if let Some(single_idx) = chosen_single {
                            let step = steps_buf.swap_remove(single_idx);
                            steps_buf.clear();
                            process_step(step);
                        } else {
                            for step in steps_buf.drain(..) {
                                process_step(step);
                            }
                        }
                        top.1 = to_visit;
                    }

                    // Advance DFS to next unexpanded child
                    let mut next_child = None;
                    while top.2 < top.1.len() {
                        let (_, child) = &top.1[top.2];
                        top.2 += 1;
                        if !expanded[*child] {
                            next_child = Some(*child);
                            break;
                        }
                    }
                    if let Some(c) = next_child {
                        expanded[c] = true;
                        on_stack[c] = true;
                        dfs_stack.push((c, Vec::new(), 0));
                    } else {
                        on_stack[sid] = false;
                        dfs_stack.pop();
                    }
                }
            }
        } else {
            let mut queue: VecDeque<usize> = (0..num_roots).collect();
            while let Some(sid) = queue.pop_front() {
                step_all_enabled_for_checker(
                    prog,
                    &states[sid],
                    full_nav,
                    &mut coverage,
                    &mut steps_buf,
                );
                for step in steps_buf.drain(..) {
                    if let Some(viol) = step.violation {
                        runtime_violations.push((sid, step.label, viol));
                        continue;
                    }
                    let (next_state, perms) = if do_sym {
                        symmetry::canonicalize_state(prog, &step.next_state)
                    } else {
                        (step.next_state, Vec::new())
                    };
                    let next_id = match state_ids.entry(next_state) {
                        Entry::Occupied(occ) => *occ.get(),
                        Entry::Vacant(vac) => {
                            if states.len() >= opts.max_states {
                                truncated = true;
                                continue;
                            }
                            let id = states.len();
                            states.push(vac.key().clone());
                            vac.insert(id);
                            edges.push(Vec::new());
                            preds.push(Vec::new());
                            parent.push(Some((sid, step.label.clone())));
                            parent_perms.push(perms);
                            queue.push_back(id);
                            id
                        }
                    };
                    edges[sid].push((step.label, next_id));
                    preds[next_id].push(sid);
                }
            }
        }

        (
            Self {
                states,
                state_ids,
                edges,
                preds,
                parent,
                parent_perms,
                runtime_violations,
                truncated,
                num_roots,
            },
            coverage,
        )
    }

    pub fn transition_count(&self) -> usize {
        self.edges.iter().map(|e| e.len()).sum()
    }

    /// Reconstructs the shortest BFS label trace from its entry root to `target`, returning `(root_sid, labels)`.
    pub fn trace_from_root(&self, target: usize) -> (usize, Vec<TransitionLabel>) {
        let mut rev = Vec::new();
        let mut cur = target;
        while let Some((p, lbl)) = &self.parent[cur] {
            rev.push(lbl.clone());
            cur = *p;
        }
        rev.reverse();
        (cur, rev)
    }

    /// Reconstructs `(root_sid, concrete_labels)` from the entry root to `target`, lifting
    /// through any recorded symmetry canonicalization permutations.
    pub fn trace_root_and_labels_concrete(
        &self,
        prog: &CompiledProgram,
        target: usize,
    ) -> (usize, Vec<TransitionLabel>) {
        let mut rev = Vec::new();
        let mut cur = target;
        while let Some((p, lbl)) = &self.parent[cur] {
            let perms = self.parent_perms.get(cur).cloned().unwrap_or_default();
            rev.push((lbl.clone(), perms));
            cur = *p;
        }
        rev.reverse();
        (cur, symmetry::lift_concrete_trace(prog, &rev))
    }

    pub fn trace_labels_to_concrete(&self, prog: &CompiledProgram, target: usize) -> Vec<TransitionLabel> {
        self.trace_root_and_labels_concrete(prog, target).1
    }

    pub fn trace_root_and_labels_with_step(
        &self,
        prog: &CompiledProgram,
        target: usize,
        extra: TransitionLabel,
    ) -> (usize, Vec<TransitionLabel>) {
        let mut rev = vec![(extra, Vec::new())];
        let mut cur = target;
        while let Some((p, lbl)) = &self.parent[cur] {
            let perms = self.parent_perms.get(cur).cloned().unwrap_or_default();
            rev.push((lbl.clone(), perms));
            cur = *p;
        }
        rev.reverse();
        (cur, symmetry::lift_concrete_trace(prog, &rev))
    }

    pub fn trace_labels_with_step(
        &self,
        prog: &CompiledProgram,
        target: usize,
        extra: TransitionLabel,
    ) -> Vec<TransitionLabel> {
        self.trace_root_and_labels_with_step(prog, target, extra).1
    }

    /// Reconstructs the shortest BFS label trace from state `0` to `target`.
    pub fn trace_labels_to(&self, target: usize) -> Vec<TransitionLabel> {
        self.trace_from_root(target).1
    }

    pub fn format_and_verify_trace(
        &self,
        prog: &CompiledProgram,
        labels: &[TransitionLabel],
        expect_runtime_violation: bool,
    ) -> (Vec<TraceStep>, bool) {
        self.format_and_verify_trace_from(prog, &prog.initial_state(), labels, expect_runtime_violation)
    }

    pub fn format_and_verify_trace_from(
        &self,
        prog: &CompiledProgram,
        root_state: &WorldState,
        labels: &[TransitionLabel],
        expect_runtime_violation: bool,
    ) -> (Vec<TraceStep>, bool) {
        let replayed = match replay_trace_from(prog, root_state, labels) {
            Ok((_, viol)) => {
                if expect_runtime_violation {
                    viol.is_some()
                } else {
                    viol.is_none()
                }
            }
            Err(_) => false,
        };

        let mut steps = Vec::new();
        let mut cur = root_state.clone();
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
                steps.push(TraceStep {
                    action: format!("{} [REPLAY MISMATCH]", prog.format_label(lbl)),
                    state_summary: prog.format_state(&cur),
                });
                break;
            }
        }
        (steps, replayed)
    }
}

/// Lazy per-state cache of open NavMap adjacency bitmasks (populated only for states that
/// actually evaluate `adjacent`, `reachable`, or `can_reach` predicates).
pub(crate) struct NavCache {
    num_states: usize,
    region_count: usize,
    /// `u32::MAX` = not computed; otherwise start index in `data` (slice of length `region_count`).
    offsets: Vec<u32>,
    data: Vec<BitSet256>,
}

impl NavCache {
    pub(crate) fn new(num_states: usize, region_count: usize) -> Self {
        Self {
            num_states,
            region_count,
            offsets: Vec::new(),
            data: Vec::new(),
        }
    }

    fn get_or_compute<'a>(
        &'a mut self,
        prog: &CompiledProgram,
        state: &WorldState,
        sid: usize,
    ) -> Option<&'a [BitSet256]> {
        if self.region_count == 0 {
            return Some(&[]);
        }
        if self.offsets.is_empty() {
            self.offsets.resize(self.num_states, u32::MAX);
        }
        let off = self.offsets[sid];
        if off != u32::MAX {
            let start = off as usize;
            return Some(&self.data[start..start + self.region_count]);
        }
        let adj = open_nav_adjacency(prog, state).ok()?;
        let len = adj.len();
        let start = self.data.len();
        self.data.extend_from_slice(&adj);
        self.offsets[sid] = start as u32;
        Some(&self.data[start..start + len])
    }
}

fn collect_declared_branches<'a>(stmts: &'a [IrActionStmt], out: &mut Vec<&'a str>) {
    for stmt in stmts {
        match stmt {
            IrActionStmt::MatchOutcome { arms } | IrActionStmt::Nondet { branches: arms } => {
                for (name, body) in arms {
                    if !out.contains(&name.as_str()) {
                        out.push(name.as_str());
                    }
                    collect_declared_branches(body, out);
                }
            }
            IrActionStmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_declared_branches(then_body, out);
                collect_declared_branches(else_body, out);
            }
            IrActionStmt::Choose {
                body, else_body, ..
            }
            | IrActionStmt::Sample {
                body, else_body, ..
            } => {
                collect_declared_branches(body, out);
                if let Some(eb) = else_body {
                    collect_declared_branches(eb, out);
                }
            }
            IrActionStmt::Assign { .. }
            | IrActionStmt::AssignIndex { .. }
            | IrActionStmt::Emit { .. }
            | IrActionStmt::Assert(_)
            | IrActionStmt::Assume(_)
            | IrActionStmt::RecordMatchArm { .. }
            | IrActionStmt::UncoveredMatch { .. } => {}
        }
    }
}

fn compute_unreachable_actions(
    prog: &CompiledProgram,
    graph: &StateGraph,
    do_fired: &[(u16, Option<String>)],
) -> Vec<String> {
    let mut fired_actions = vec![false; prog.actions.len()];
    let mut fired_branches: HashSet<(u16, &str)> = HashSet::new();

    for outs in &graph.edges {
        for (lbl, _) in outs {
            if let TransitionLabel::Action {
                action_id, branch, ..
            } = lbl
            {
                fired_actions[*action_id as usize] = true;
                if let Some(b) = branch {
                    fired_branches.insert((*action_id, b.as_str()));
                }
            }
        }
    }
    for (aid, branch) in do_fired {
        fired_actions[*aid as usize] = true;
        if let Some(b) = branch {
            fired_branches.insert((*aid, b.as_str()));
        }
    }

    let mut unreachable = Vec::new();
    for act in &prog.actions {
        let mut declared_branches = Vec::new();
        collect_declared_branches(&act.body, &mut declared_branches);
        if declared_branches.is_empty() {
            if !fired_actions[act.id as usize] {
                unreachable.push(act.name.clone());
            }
        } else {
            for b in declared_branches {
                if !fired_branches.contains(&(act.id, b)) {
                    unreachable.push(format!("{}::{b}", act.name));
                }
            }
        }
    }
    unreachable
}

fn compute_unreachable_choices(
    prog: &CompiledProgram,
    graph: &StateGraph,
    extra_fired_choices: &HashSet<(u16, u16, u16)>,
    extra_fired_outcomes: &HashSet<String>,
) -> Vec<String> {
    let mut fired_choices: HashSet<(u16, u16, u16)> = extra_fired_choices.clone();
    let mut fired_outcomes: HashSet<&str> =
        extra_fired_outcomes.iter().map(|s| s.as_str()).collect();
    for (sid, outs) in graph.edges.iter().enumerate() {
        let cursor_opt = graph.states[sid].dialogue.as_ref();
        for (lbl, _) in outs {
            match lbl {
                TransitionLabel::ChooseDialogue {
                    node_id,
                    choice_idx,
                    outcomes,
                    ..
                } => {
                    if let Some(cursor) = cursor_opt
                        && *node_id == cursor.node_id
                    {
                        fired_choices.insert((cursor.node_id, cursor.pc, *choice_idx));
                    }
                    for o in outcomes {
                        fired_outcomes.insert(o.as_str());
                    }
                }
                TransitionLabel::EnterDialogue { outcomes, .. } => {
                    for o in outcomes {
                        fired_outcomes.insert(o.as_str());
                    }
                }
                _ => {}
            }
        }
    }

    let mut unreachable = Vec::new();
    for node in &prog.nodes {
        for (pc, instr) in node.instrs.iter().enumerate() {
            if let DialogueInstr::Choice { options } = instr {
                for (idx, opt) in options.iter().enumerate() {
                    if !fired_choices.contains(&(node.id, pc as u16, idx as u16)) {
                        unreachable.push(format!("{} -> {}", node.title, opt.label));
                    }
                }
            }
        }
    }
    for chk in &prog.inline_checks {
        let node_title = &prog.nodes[chk.node_id as usize].title;
        let pass_tag = format!("{}::Pass", chk.name);
        let fail_tag = format!("{}::Fail", chk.name);
        if !fired_outcomes.contains(pass_tag.as_str()) {
            unreachable.push(format!("{node_title} -> check {pass_tag}"));
        }
        if !fired_outcomes.contains(fail_tag.as_str()) {
            unreachable.push(format!("{node_title} -> check {fail_tag}"));
        }
    }
    unreachable
}

pub fn check_program(prog: &CompiledProgram, cfg: CheckConfig) -> CheckReport {
    check_program_with_options(prog, CheckOptions::from(cfg))
}

pub fn check_program_with_options(prog: &CompiledProgram, opts: CheckOptions) -> CheckReport {
    check_program_from_roots_with_options(prog, prog.initial_states(), opts).0
}

pub(crate) fn check_program_from_roots_with_graph(
    prog: &CompiledProgram,
    roots: Vec<WorldState>,
    cfg: CheckConfig,
) -> (CheckReport, StateGraph) {
    check_program_from_roots_with_options(prog, roots, CheckOptions::from(cfg))
}

/// Explores a concrete ambient dialogue subgraph from a single reachable non-dialogue `state`,
/// returning the first runtime violation (and its local ambient transition label sequence) if any.
pub(crate) fn find_concrete_ambient_violation(
    prog: &CompiledProgram,
    state: &WorldState,
) -> Option<(Vec<TransitionLabel>, RuntimeViolation)> {
    let mut cov = StepCoverage::default();
    let mut steps_buf = Vec::new();
    for node in &prog.nodes {
        if !node.ambient || node.location.is_none() {
            continue;
        }
        enter_dialogue_for_checker(prog, state, node.id, &mut cov, &mut steps_buf);
        let mut seen: HashSet<(u16, u16, u64)> = HashSet::new();
        let mut queue: VecDeque<(WorldState, Vec<TransitionLabel>)> = VecDeque::new();
        for step in steps_buf.drain(..) {
            if let Some(viol) = step.violation {
                return Some((vec![step.label], viol));
            }
            if let Some(cur) = &step.next_state.dialogue {
                let key = (cur.node_id, cur.pc, cur.detour_stack);
                if seen.insert(key) {
                    queue.push_back((step.next_state, vec![step.label]));
                }
            }
        }
        while let Some((cur_st, path)) = queue.pop_front() {
            for step in step_all_enabled(prog, &cur_st) {
                let mut next_path = path.clone();
                next_path.push(step.label);
                if let Some(viol) = step.violation {
                    return Some((next_path, viol));
                }
                if let Some(cur) = &step.next_state.dialogue {
                    let key = (cur.node_id, cur.pc, cur.detour_stack);
                    if seen.insert(key) {
                        queue.push_back((step.next_state, next_path));
                    }
                }
            }
        }
    }
    None
}

/// Zero-state-cost post-reachability audit for `ambient` read-only dialogue nodes.
///
/// Explores every location-bound `ambient` node from every reachable non-dialogue state in
/// `graph` without adding a single state or bit to `StateGraph`, collecting runtime violations
/// (with `replay_trace`-verified traces), reached ambient nodes, fired choices/passive checks,
/// and hit `<<match>>` arms.
fn verify_ambient_nodes_explicit(
    prog: &CompiledProgram,
    graph: &StateGraph,
    coverage: &mut StepCoverage,
    extra_fired_choices: &mut HashSet<(u16, u16, u16)>,
    extra_fired_outcomes: &mut HashSet<String>,
    runtime_errors: &mut Vec<PropertyReport>,
) {
    let ambient_entries: Vec<u16> = prog
        .nodes
        .iter()
        .filter(|n| n.ambient && n.location.is_some())
        .map(|n| n.id)
        .collect();
    if ambient_entries.is_empty() {
        return;
    }
    let full_nav = step_preconditions_use_nav(prog);
    let mut steps_buf = Vec::with_capacity(8);

    for (sid, st) in graph.states.iter().enumerate() {
        if st.dialogue.is_some() {
            continue;
        }
        for &entry_nid in &ambient_entries {
            enter_dialogue_for_checker(prog, st, entry_nid, coverage, &mut steps_buf);
            if steps_buf.is_empty() {
                continue;
            }
            let mut seen: HashSet<(u16, u16, u64)> = HashSet::new();
            let mut queue: VecDeque<(WorldState, Vec<TransitionLabel>)> = VecDeque::new();
            for step in steps_buf.drain(..) {
                if let TransitionLabel::EnterDialogue { outcomes, .. } = &step.label {
                    for o in outcomes {
                        extra_fired_outcomes.insert(o.clone());
                    }
                }
                if let Some(viol) = step.violation {
                    if runtime_errors.is_empty() {
                        let (root_sid, mut labels) =
                            graph.trace_root_and_labels_concrete(prog, sid);
                        labels.push(step.label);
                        let (trace, replayed) = graph.format_and_verify_trace_from(
                            prog,
                            &graph.states[root_sid],
                            &labels,
                            true,
                        );
                        runtime_errors.push(PropertyReport {
                            name: "RuntimeContracts".into(),
                            kind: "contract".into(),
                            verdict: Verdict::Fail,
                            detail: format!(
                                "runtime contract/bounds violation in ambient dialogue: {viol:?}"
                            ),
                            trace,
                            cycle: Vec::new(),
                            trace_replayed: replayed,
                        });
                    }
                    continue;
                }
                if let Some(cur) = &step.next_state.dialogue {
                    let key = (cur.node_id, cur.pc, cur.detour_stack);
                    if seen.insert(key) {
                        queue.push_back((step.next_state, vec![step.label]));
                    }
                }
            }

            while let Some((cur_st, path)) = queue.pop_front() {
                let cursor_pair = cur_st.dialogue.as_ref().map(|c| (c.node_id, c.pc));
                step_all_enabled_for_checker(prog, &cur_st, full_nav, coverage, &mut steps_buf);
                for step in steps_buf.drain(..) {
                    if let TransitionLabel::ChooseDialogue {
                        node_id,
                        choice_idx,
                        outcomes,
                        ..
                    } = &step.label
                    {
                        if let Some((cnid, cpc)) = cursor_pair
                            && *node_id == cnid
                        {
                            extra_fired_choices.insert((cnid, cpc, *choice_idx));
                        }
                        for o in outcomes {
                            extra_fired_outcomes.insert(o.clone());
                        }
                    }
                    if let Some(viol) = step.violation {
                        if runtime_errors.is_empty() {
                            let (root_sid, mut labels) =
                                graph.trace_root_and_labels_concrete(prog, sid);
                            labels.extend(path.iter().cloned());
                            labels.push(step.label);
                            let (trace, replayed) = graph.format_and_verify_trace_from(
                                prog,
                                &graph.states[root_sid],
                                &labels,
                                true,
                            );
                            runtime_errors.push(PropertyReport {
                                name: "RuntimeContracts".into(),
                                kind: "contract".into(),
                                verdict: Verdict::Fail,
                                detail: format!(
                                    "runtime contract/bounds violation in ambient dialogue: {viol:?}"
                                ),
                                trace,
                                cycle: Vec::new(),
                                trace_replayed: replayed,
                            });
                        }
                        continue;
                    }
                    if let Some(cur) = &step.next_state.dialogue {
                        let key = (cur.node_id, cur.pc, cur.detour_stack);
                        if seen.insert(key) {
                            let mut next_path = path.clone();
                            next_path.push(step.label);
                            queue.push_back((step.next_state, next_path));
                        }
                    }
                }
            }
        }
    }
}

fn check_program_from_roots_with_options(
    prog: &CompiledProgram,
    roots: Vec<WorldState>,
    opts: CheckOptions,
) -> (CheckReport, StateGraph) {
    let cfg = CheckConfig {
        max_states: opts.max_states,
    };
    let (graph, mut coverage) = StateGraph::explore_with_options_inner(prog, roots, opts);
    let mut nav_cache = NavCache::new(graph.states.len(), prog.regions.len());
    let mut runtime_errors = Vec::new();
    let mut extra_fired_choices: HashSet<(u16, u16, u16)> = HashSet::new();
    let mut extra_fired_outcomes: HashSet<String> = HashSet::new();

    if let Some((sid, lbl, viol)) = graph.runtime_violations.first() {
        let (root_sid, labels) = graph.trace_root_and_labels_with_step(prog, *sid, lbl.clone());
        let (trace, replayed) =
            graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, true);
        runtime_errors.push(PropertyReport {
            name: "RuntimeContracts".into(),
            kind: "contract".into(),
            verdict: Verdict::Fail,
            detail: format!("runtime contract/bounds violation: {viol:?}"),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        });
    }

    verify_ambient_nodes_explicit(
        prog,
        &graph,
        &mut coverage,
        &mut extra_fired_choices,
        &mut extra_fired_outcomes,
        &mut runtime_errors,
    );

    let mut properties = Vec::new();
    let mut convergence_audits = Vec::new();
    for prop in &prog.properties {
        let report = match prop {
            IrProperty::Invariant { name, expr } => {
                check_invariant(prog, &graph, name, expr, &mut nav_cache)
            }
            IrProperty::TransitionInvariant { name, expr } => {
                check_transition_invariant(prog, &graph, name, expr)
            }
            IrProperty::DeadlockFree { name, unless } => {
                check_deadlock_free(prog, &graph, name, unless.as_ref(), &mut nav_cache)
            }
            IrProperty::Reachable { name, expr } => {
                check_reachable(prog, &graph, name, expr, &mut nav_cache)
            }
            IrProperty::NoSoftlock { name, formula } => {
                check_ctl(prog, &graph, name, "no_softlock", formula, &mut nav_cache)
            }
            IrProperty::Ctl { name, formula } => {
                check_ctl(prog, &graph, name, "ctl", formula, &mut nav_cache)
            }
            IrProperty::Temporal {
                name,
                fairness,
                prop,
            } => check_temporal(prog, &graph, name, fairness, prop, &mut nav_cache),
            IrProperty::MeaningfulChoice {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                strict,
            } => {
                let (rep, audit) = braid::check_meaningful_choice(
                    prog,
                    &graph,
                    name,
                    branch_a,
                    branch_b,
                    convergence,
                    observables,
                    *strict,
                    &mut nav_cache,
                );
                convergence_audits.push(audit);
                rep
            }
            IrProperty::ReactionCoverage {
                name,
                convergence,
                observables,
                min_distinct,
            } => {
                let (rep, audit) = braid::check_reaction_coverage(
                    prog,
                    &graph,
                    name,
                    convergence,
                    observables,
                    *min_distinct,
                    &mut nav_cache,
                );
                convergence_audits.push(audit);
                rep
            }
            IrProperty::ProbMin {
                name,
                target,
                op,
                num,
                den,
            } => stats::check_prob_property(
                prog,
                &graph,
                name,
                false,
                target,
                *op,
                *num,
                *den,
                &mut nav_cache,
            ),
            IrProperty::ProbMax {
                name,
                target,
                op,
                num,
                den,
            } => stats::check_prob_property(
                prog,
                &graph,
                name,
                true,
                target,
                *op,
                *num,
                *den,
                &mut nav_cache,
            ),
            IrProperty::ChoiceImpact {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                min_tv_num,
                min_tv_den,
            } => stats::check_choice_impact(
                prog,
                &graph,
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                *min_tv_num,
                *min_tv_den,
                &mut nav_cache,
            ),
            IrProperty::FailsafeCompletable {
                name,
                goal,
                unless,
                actors,
                adversary_statuses,
                strike,
                max_kills,
            } => {
                let spec = failsafe::FailsafeSpec {
                    name: name.clone(),
                    goal: goal.clone(),
                    unless: unless.clone(),
                    actors: actors.clone(),
                    adversary_statuses: adversary_statuses.clone(),
                    strike: *strike,
                    max_kills: *max_kills,
                    synthesized_from_no_softlock: false,
                };
                failsafe::check_failsafe_explicit(prog, &spec, opts).0
            }
            IrProperty::MissableAfter {
                name,
                after,
                target,
                already_satisfied,
                unless,
                strict_closure,
                ..
            } => phases::check_missable_explicit(
                prog,
                &graph,
                name,
                after,
                target,
                already_satisfied,
                unless.as_ref(),
                *strict_closure,
                &mut nav_cache,
            ),
            IrProperty::RestSafe {
                name,
                clock_id,
                formula,
                ..
            } => clocks::check_rest_safe_explicit(
                prog,
                &graph,
                name,
                *clock_id,
                formula,
                &mut nav_cache,
            ),
            IrProperty::DeadlineFeasible {
                name,
                clock_id,
                before_deadline_target,
                ..
            } => clocks::check_deadline_feasible_explicit(
                prog,
                &graph,
                name,
                *clock_id,
                before_deadline_target,
                &mut nav_cache,
            ),
            IrProperty::CoReachable {
                name,
                expr_a,
                expr_b,
                ..
            } => runs::check_co_reachable_explicit(
                prog,
                &graph,
                name,
                expr_a,
                expr_b,
                &mut nav_cache,
            ),
            IrProperty::MutuallyExclusive {
                name,
                expr_a,
                expr_b,
                ..
            } => runs::check_mutually_exclusive_explicit(
                prog,
                &graph,
                name,
                expr_a,
                expr_b,
                &mut nav_cache,
            ),
        };
        properties.push(report);
    }

    let overall_pass = runtime_errors.is_empty()
        && !graph.truncated
        && properties.iter().all(|p| p.verdict == Verdict::Pass);

    let visited_union = graph
        .states
        .iter()
        .fold(coverage.nodes_visited, |acc, st| acc.union(st.visited_nodes));
    let unreachable_nodes = prog
        .nodes
        .iter()
        .filter(|n| !visited_union.contains(n.id as u32))
        .map(|n| n.title.clone())
        .collect();
    let unreachable_actions = compute_unreachable_actions(prog, &graph, &coverage.do_fired);
    let unreachable_choices = compute_unreachable_choices(
        prog,
        &graph,
        &extra_fired_choices,
        &extra_fired_outcomes,
    );
    let hit_arms: HashSet<(u16, u16)> = coverage.match_arms_hit.into_iter().collect();
    let mut unreachable_match_arms = Vec::new();
    for table in &prog.reaction_tables {
        for (arm_idx, arm) in table.arms.iter().enumerate() {
            if !hit_arms.contains(&(table.id, arm_idx as u16)) {
                unreachable_match_arms.push(format!("{} :: {}", table.name, arm.pattern_label));
            }
        }
    }
    let hit_interjs: HashSet<u16> = coverage.interjections_hit.into_iter().collect();
    let mut unreachable_interjections = Vec::new();
    for ij in &prog.interjections {
        if !hit_interjs.contains(&ij.id) {
            let node_title = &prog.nodes[ij.node_id as usize].title;
            let actor_name = &prog.actors[ij.actor_id as usize].name;
            let label = match &ij.slot {
                Some(s) => format!("{node_title} :: {actor_name}@{s}"),
                None => format!("{node_title} :: {actor_name}"),
            };
            unreachable_interjections.push(label);
        }
    }

    let report = CheckReport {
        states_explored: graph.states.len(),
        transitions_explored: graph.transition_count(),
        truncated: graph.truncated,
        max_states: cfg.max_states,
        assumptions: prog.assumptions.clone(),
        runtime_errors,
        properties,
        overall_pass,
        unreachable_nodes,
        unreachable_actions,
        unreachable_choices,
        unreachable_match_arms,
        unreachable_interjections,
        convergence_audits,
    };
    (report, graph)
}

pub(crate) fn eval_expr_on_cached(
    prog: &CompiledProgram,
    state: &WorldState,
    sid: usize,
    expr: &IrExpr,
    uses_nav: bool,
    nav_cache: &mut NavCache,
) -> bool {
    if !uses_nav {
        return eval_bool_with_nav(expr, EvalCtx::new(prog, state), None).unwrap_or(false);
    }
    // Preserve short-circuiting so nav adjacency is only computed when the guarded side runs.
    if let IrExpr::Binary(op @ (BinaryOp::Implies | BinaryOp::And | BinaryOp::Or), lhs, rhs) = expr
        && !expr_uses_nav(lhs)
    {
        let l = eval_bool_with_nav(lhs, EvalCtx::new(prog, state), None).unwrap_or(false);
        return match op {
            BinaryOp::Implies => !l || eval_expr_on_cached(prog, state, sid, rhs, true, nav_cache),
            BinaryOp::And => l && eval_expr_on_cached(prog, state, sid, rhs, true, nav_cache),
            BinaryOp::Or => l || eval_expr_on_cached(prog, state, sid, rhs, true, nav_cache),
            _ => unreachable!(),
        };
    }
    let cached = nav_cache.get_or_compute(prog, state, sid);
    eval_bool_with_nav(expr, EvalCtx::new(prog, state), cached).unwrap_or(false)
}

pub(crate) fn check_invariant(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    expr: &IrExpr,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    let uses_nav = expr_uses_nav(expr);
    for (sid, st) in graph.states.iter().enumerate() {
        if !eval_expr_on_cached(prog, st, sid, expr, uses_nav, nav_cache) {
            let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sid);
            let (trace, replayed) =
                graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
            return PropertyReport {
                name: name.into(),
                kind: "invariant".into(),
                verdict: Verdict::Fail,
                detail: format!("invariant violated in state #{sid} ({})", prog.format_state(st)),
                trace,
                cycle: Vec::new(),
                trace_replayed: replayed,
            };
        }
    }
    if graph.truncated {
        return bounded_unknown(name, "invariant");
    }
    PropertyReport {
        name: name.into(),
        kind: "invariant".into(),
        verdict: Verdict::Pass,
        detail: format!("held across all {} reachable states", graph.states.len()),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

pub(crate) fn check_transition_invariant(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    expr: &IrExpr,
) -> PropertyReport {
    for (sid, outs) in graph.edges.iter().enumerate() {
        let pre = &graph.states[sid];
        for (lbl, next_id) in outs {
            let post = &graph.states[*next_id];
            let ok = eval_bool(
                expr,
                EvalCtx {
                    prog,
                    state: pre,
                    post_state: Some(post),
                    old_vars: Some(&pre.vars),
                    quant_bindings: &[],
                    locals: &[],
                },
            )
            .unwrap_or(false);
            if !ok {
                let (root_sid, labels) = graph.trace_root_and_labels_with_step(prog, sid, lbl.clone());
                let (trace, replayed) =
                    graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
                return PropertyReport {
                    name: name.into(),
                    kind: "transition_invariant".into(),
                    verdict: Verdict::Fail,
                    detail: format!(
                        "transition invariant violated by '{}' ({}) -> ({})",
                        prog.format_label(lbl),
                        prog.format_state(pre),
                        prog.format_state(post)
                    ),
                    trace,
                    cycle: Vec::new(),
                    trace_replayed: replayed,
                };
            }
        }
    }
    if graph.truncated {
        return bounded_unknown(name, "transition_invariant");
    }
    PropertyReport {
        name: name.into(),
        kind: "transition_invariant".into(),
        verdict: Verdict::Pass,
        detail: format!(
            "held across all {} transitions",
            graph.transition_count()
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

fn check_deadlock_free(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    unless: Option<&IrExpr>,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    if graph.truncated {
        return bounded_unknown(name, "deadlock_free");
    }
    let uses_nav = unless.is_some_and(expr_uses_nav);
    for (sid, st) in graph.states.iter().enumerate() {
        if graph.edges[sid].is_empty() {
            let allowed_terminal =
                unless.is_some_and(|u| eval_expr_on_cached(prog, st, sid, u, uses_nav, nav_cache));
            if !allowed_terminal {
                let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sid);
                let (trace, replayed) =
                    graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
                return PropertyReport {
                    name: name.into(),
                    kind: "deadlock_free".into(),
                    verdict: Verdict::Fail,
                    detail: format!(
                        "deadlock (0 enabled transitions) in non-terminal state #{sid} ({})",
                        prog.format_state(st)
                    ),
                    trace,
                    cycle: Vec::new(),
                    trace_replayed: replayed,
                };
            }
        }
    }
    PropertyReport {
        name: name.into(),
        kind: "deadlock_free".into(),
        verdict: Verdict::Pass,
        detail: "all non-terminal states have at least one enabled transition".into(),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

pub(crate) fn check_reachable(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    expr: &IrExpr,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    let uses_nav = expr_uses_nav(expr);
    for (sid, st) in graph.states.iter().enumerate() {
        if eval_expr_on_cached(prog, st, sid, expr, uses_nav, nav_cache) {
            let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sid);
            let (trace, replayed) =
                graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
            return PropertyReport {
                name: name.into(),
                kind: "reachable".into(),
                verdict: Verdict::Pass,
                detail: format!("witness found in {} step(s) (state #{sid})", labels.len()),
                trace,
                cycle: Vec::new(),
                trace_replayed: replayed,
            };
        }
    }
    if graph.truncated {
        return bounded_unknown(name, "reachable");
    }
    PropertyReport {
        name: name.into(),
        kind: "reachable".into(),
        verdict: Verdict::Fail,
        detail: format!(
            "target predicate is UNREACHABLE across all {} states (dead dialogue/ending)",
            graph.states.len()
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

pub(crate) fn bounded_unknown(name: &str, kind: &str) -> PropertyReport {
    PropertyReport {
        name: name.into(),
        kind: kind.into(),
        verdict: Verdict::BoundedUnknown,
        detail: "exploration hit max_states cap; failing closed per Hard-Core Invariant I5".into(),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: false,
    }
}

/// Differential oracle hook exposing `ctl::eval_ctl_set_with` for external Lean 4 verification.
#[doc(hidden)]
pub fn eval_ctl_on_graph(
    graph: &StateGraph,
    formula: &jaquay_ir::IrCtlFormula,
    atom: &dyn Fn(&IrExpr, usize) -> bool,
) -> Vec<bool> {
    ctl::eval_ctl_set_with(graph, formula, atom)
}

/// Differential oracle hook exposing `ltl::find_fair_cycle_or_stutter` for external Lean 4 verification.
#[doc(hidden)]
pub fn find_fair_cycle_on_graph(
    graph: &StateGraph,
    sub_nodes: &HashSet<usize>,
    fairness: &[jaquay_lang::FairnessClause],
    matcher: &dyn Fn(&TransitionLabel, &str) -> bool,
) -> Option<(usize, Vec<TransitionLabel>)> {
    ltl::find_fair_cycle_or_stutter(matcher, graph, sub_nodes, fairness)
}

#[cfg(test)]
mod oracle_tests;
