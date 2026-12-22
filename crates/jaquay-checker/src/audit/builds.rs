//! Per-build passive/anti-passive voice coverage, ending parity, and temporal low-then-high
//! skill-chain satisfiability audits (`jaquay builds`, Issue #29).

use crate::{CheckOptions, StateGraph, SymbolicConfig, SymbolicError};
use jaquay_ir::{
    BitSet256, CompiledProgram, EvalCtx, IrChainStage, IrCtlFormula, IrExpr, IrProperty,
    TransitionLabel, WorldState, eval_bool_with_nav, expr_uses_nav, open_nav_adjacency,
    passives_fired_by_ambient, passives_fired_by_dialogue_step, render_expr, replay_trace_from,
};
use jaquay_lang::PassiveCheckKind;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, VecDeque};

/// Configuration for `audit_builds_explicit` / `audit_builds_symbolic`.
#[derive(Debug, Clone)]
pub struct BuildAuditConfig {
    pub max_states: usize,
    /// Optional explicit ending predicates (`--ending <expr>`) overriding auto-discovered endings.
    pub extra_endings: Vec<(String, IrExpr)>,
}

impl Default for BuildAuditConfig {
    fn default() -> Self {
        Self {
            max_states: 200_000,
            extra_endings: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum BuildCoverageVerdict {
    Reachable,
    Unreachable,
    BoundedUnknown,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ChainVerdict {
    Satisfiable,
    Unsatisfiable,
    BoundedUnknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildEndingStatus {
    pub name: String,
    pub verdict: BuildCoverageVerdict,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildChainResult {
    pub chain_name: String,
    pub auto_detected: bool,
    pub stages: Vec<String>,
    pub verdict: ChainVerdict,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub failing_stage: Option<usize>,
    pub detail: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub witness_trace: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildProfileReport {
    pub name: String,
    pub initial_state_count: usize,
    pub reachable_states: u128,
    pub truncated: bool,
    pub reachable_passive_count: usize,
    pub reachable_antipassive_count: usize,
    pub reachable_passive_ids: Vec<u16>,
    pub reachable_passive_names: Vec<String>,
    pub reachable_antipassive_names: Vec<String>,
    pub endings: Vec<BuildEndingStatus>,
    pub chains: Vec<BuildChainResult>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PassiveCoverageSummary {
    pub id: u16,
    pub name: String,
    pub kind: PassiveCheckKind,
    pub node: String,
    pub guard: String,
    pub reachable_in_builds: Vec<String>,
    pub verdict: BuildCoverageVerdict,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub build_exclusive: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EndingParityGap {
    pub ending_name: String,
    pub reachable_in: Vec<String>,
    pub unreachable_in: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChainAggregateSummary {
    pub chain_name: String,
    pub auto_detected: bool,
    pub stages: Vec<String>,
    pub verdict: ChainVerdict,
    pub satisfiable_in_builds: Vec<String>,
    pub unsatisfiable_in_builds: Vec<String>,
    pub detail: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BuildAuditReport {
    pub backend: String,
    pub truncated: bool,
    pub builds: Vec<BuildProfileReport>,
    pub passive_coverage: Vec<PassiveCoverageSummary>,
    pub unreachable_passives: Vec<String>,
    pub unreachable_antipassives: Vec<String>,
    pub ending_parity_gaps: Vec<EndingParityGap>,
    pub chains: Vec<ChainAggregateSummary>,
    pub unsatisfiable_chains: Vec<String>,
}

#[derive(Debug, Clone)]
pub(crate) struct AuditChainSpec {
    pub name: String,
    pub auto_detected: bool,
    pub stages: Vec<IrChainStage>,
}

/// Resolves named starting build partitions (explicit `build` profiles or `one_of` fallback).
pub(crate) fn resolve_build_partitions(prog: &CompiledProgram) -> Vec<(String, Vec<WorldState>)> {
    if !prog.builds.is_empty() {
        return prog
            .builds
            .iter()
            .enumerate()
            .map(|(bi, b)| (b.name.clone(), prog.build_initial_states(bi)))
            .collect();
    }
    let roots = prog.initial_states();
    if roots.len() <= 1 {
        return vec![("default".to_string(), roots)];
    }
    let mut diff_vars: Vec<usize> = Vec::new();
    for vid in 0..prog.vars.len() {
        let first = roots[0].vars[vid];
        if roots.iter().any(|s| s.vars[vid] != first) {
            diff_vars.push(vid);
        }
    }
    roots
        .into_iter()
        .enumerate()
        .map(|(idx, st)| {
            let label = if diff_vars.is_empty() {
                format!("init#{idx}")
            } else {
                let parts: Vec<String> = diff_vars
                    .iter()
                    .map(|&vid| {
                        let v = &prog.vars[vid];
                        format!("{}={}", v.name, prog.format_value(&v.ty, st.vars[vid]))
                    })
                    .collect();
                format!("init#{idx} ({})", parts.join(", "))
            };
            (label, vec![st])
        })
        .collect()
}

fn extract_ctl_goal_atom(formula: &IrCtlFormula) -> Option<IrExpr> {
    match formula {
        IrCtlFormula::EF(inner) => match inner.as_ref() {
            IrCtlFormula::Atom(e) => Some(e.clone()),
            other => extract_ctl_goal_atom(other),
        },
        IrCtlFormula::AG(inner) => match inner.as_ref() {
            IrCtlFormula::Implies(_, rhs) => extract_ctl_goal_atom(rhs),
            other => extract_ctl_goal_atom(other),
        },
        _ => None,
    }
}

/// Collects ending predicates to audit across builds (`--ending` overrides or property/tag discovery).
pub(crate) fn collect_audit_endings(
    prog: &CompiledProgram,
    extra: &[(String, IrExpr)],
) -> Vec<(String, IrExpr)> {
    if !extra.is_empty() {
        return extra.to_vec();
    }
    let mut out: Vec<(String, IrExpr)> = Vec::new();
    let mut seen_exprs: Vec<IrExpr> = Vec::new();
    let mut push_unique = |name: String, expr: IrExpr| {
        if !seen_exprs.contains(&expr) {
            seen_exprs.push(expr.clone());
            out.push((name, expr));
        }
    };
    for prop in &prog.properties {
        match prop {
            IrProperty::NoSoftlock { name, formula } => {
                if let Some(goal) = extract_ctl_goal_atom(formula) {
                    push_unique(format!("goal:{name}"), goal);
                }
            }
            IrProperty::Reachable { name, expr } => {
                push_unique(format!("reachable:{name}"), expr.clone());
            }
            IrProperty::FailsafeCompletable { name, goal, .. } => {
                push_unique(format!("goal:{name}"), goal.clone());
            }
            _ => {}
        }
    }
    for t in &prog.tags {
        let lower = t.name.to_ascii_lowercase();
        if lower.contains("end") || lower.contains("victory") || lower.contains("win") {
            push_unique(format!("tag:{}", t.name), t.expr.clone());
        }
    }
    out
}

/// Collects explicit `chain` declarations plus auto-detected same-voice `antipassive(V) -> passive(V)` chains.
pub(crate) fn collect_audit_chains(prog: &CompiledProgram) -> Vec<AuditChainSpec> {
    let mut out: Vec<AuditChainSpec> = prog
        .chains
        .iter()
        .map(|c| AuditChainSpec {
            name: c.name.clone(),
            auto_detected: false,
            stages: c.stages.clone(),
        })
        .collect();

    let mut by_voice: BTreeMap<String, (Vec<u16>, Vec<u16>)> = BTreeMap::new();
    for p in &prog.passive_checks {
        let entry = by_voice.entry(p.name.clone()).or_default();
        match p.kind {
            PassiveCheckKind::AntiPassive => entry.0.push(p.id),
            PassiveCheckKind::Passive => entry.1.push(p.id),
        }
    }
    for (voice, (anti_ids, pass_ids)) in by_voice {
        if anti_ids.is_empty() || pass_ids.is_empty() {
            continue;
        }
        let stages = vec![
            IrChainStage::PassiveCheck {
                passive_ids: anti_ids,
                label: format!("antipassive({voice})"),
            },
            IrChainStage::PassiveCheck {
                passive_ids: pass_ids,
                label: format!("passive({voice})"),
            },
        ];
        let already = out.iter().any(|c| c.stages == stages);
        if !already {
            out.push(AuditChainSpec {
                name: format!("auto:{voice}"),
                auto_detected: true,
                stages,
            });
        }
    }
    out
}

pub(crate) fn stage_label(prog: &CompiledProgram, stage: &IrChainStage) -> String {
    match stage {
        IrChainStage::PassiveCheck { label, .. } => label.clone(),
        IrChainStage::StatePred { expr, .. } => render_expr(prog, expr),
    }
}

#[derive(Clone, Copy)]
enum ExplicitStageStep {
    Ambient,
    Edge { edge_idx: usize, next_sid: usize },
}

fn eval_bool_cached(
    prog: &CompiledProgram,
    graph: &StateGraph,
    sid: usize,
    expr: &IrExpr,
    uses_nav: bool,
    nav_cache: &mut [Option<Vec<BitSet256>>],
) -> bool {
    let nav = if uses_nav {
        if nav_cache[sid].is_none() {
            nav_cache[sid] = open_nav_adjacency(prog, &graph.states[sid]).ok();
        }
        nav_cache[sid].as_deref()
    } else {
        None
    };
    eval_bool_with_nav(expr, EvalCtx::new(prog, &graph.states[sid]), nav).unwrap_or(false)
}

fn backward_reach_with_hops(
    graph: &StateGraph,
    target: &[bool],
) -> (Vec<bool>, Vec<Option<(usize, usize)>>) {
    let n = graph.states.len();
    let mut can = target.to_vec();
    let mut hop: Vec<Option<(usize, usize)>> = vec![None; n];
    let mut q = VecDeque::new();
    for (s, &is_t) in target.iter().enumerate() {
        if is_t {
            q.push_back(s);
        }
    }
    while let Some(v) = q.pop_front() {
        for &u in &graph.preds[v] {
            if !can[u]
                && let Some(eidx) = graph.edges[u].iter().position(|&(_, nxt)| nxt == v) {
                    can[u] = true;
                    hop[u] = Some((eidx, v));
                    q.push_back(u);
                }
        }
    }
    (can, hop)
}

fn root_and_prefix_labels(graph: &StateGraph, mut sid: usize) -> (usize, Vec<TransitionLabel>) {
    let mut rev = Vec::new();
    while let Some((pid, lbl)) = &graph.parent[sid] {
        rev.push(lbl.clone());
        sid = *pid;
    }
    rev.reverse();
    (sid, rev)
}

fn depth_from_root(graph: &StateGraph, mut sid: usize) -> usize {
    let mut d = 0usize;
    while let Some((pid, _)) = graph.parent[sid] {
        d += 1;
        sid = pid;
    }
    d
}

#[allow(clippy::too_many_arguments)]
fn eval_chain_explicit(
    prog: &CompiledProgram,
    graph: &StateGraph,
    build_name: &str,
    chain: &AuditChainSpec,
    ambient_passives: &[Vec<bool>],
    edge_passives: &[Vec<(usize, usize, usize)>],
    nav_cache: &mut [Option<Vec<BitSet256>>],
) -> BuildChainResult {
    let n = graph.states.len();
    let k = chain.stages.len();
    let stage_labels: Vec<String> = chain.stages.iter().map(|s| stage_label(prog, s)).collect();

    let mut stage_reached: Vec<Vec<bool>> = vec![vec![false; n]; k];
    let mut can_finish: Vec<Vec<bool>> = vec![vec![false; n]; k];
    let mut stage_steps: Vec<Vec<Option<ExplicitStageStep>>> = vec![vec![None; n]; k];
    let mut to_next_stage: Vec<Vec<Option<(usize, usize)>>> = vec![vec![None; n]; k];

    for j in (0..k).rev() {
        let after_ok = if j + 1 == k {
            vec![true; n]
        } else {
            let (reach_next, hops) = backward_reach_with_hops(graph, &can_finish[j + 1]);
            to_next_stage[j] = hops;
            reach_next
        };

        match &chain.stages[j] {
            IrChainStage::StatePred { expr, .. } => {
                let uses_nav = expr_uses_nav(expr);
                for u in 0..n {
                    if eval_bool_cached(prog, graph, u, expr, uses_nav, nav_cache) {
                        stage_reached[j][u] = true;
                        if after_ok[u] {
                            can_finish[j][u] = true;
                        }
                    }
                }
            }
            IrChainStage::PassiveCheck { passive_ids, .. } => {
                for &pid in passive_ids {
                    let pid_idx = pid as usize;
                    for u in 0..n {
                        if ambient_passives[pid_idx][u] {
                            stage_reached[j][u] = true;
                            if after_ok[u] && !can_finish[j][u] {
                                can_finish[j][u] = true;
                                stage_steps[j][u] = Some(ExplicitStageStep::Ambient);
                            }
                        }
                    }
                    for &(u, eidx, v) in &edge_passives[pid_idx] {
                        stage_reached[j][u] = true;
                        if after_ok[v] && !can_finish[j][u] {
                            can_finish[j][u] = true;
                            stage_steps[j][u] = Some(ExplicitStageStep::Edge {
                                edge_idx: eidx,
                                next_sid: v,
                            });
                        }
                    }
                }
            }
        }
    }

    if let Some(start_s0) = (0..n)
        .filter(|&s| can_finish[0][s])
        .min_by_key(|&s| depth_from_root(graph, s))
    {
        let (root_sid, mut labels) = root_and_prefix_labels(graph, start_s0);
        let mut cur = start_s0;
        for j in 0..k {
            if let Some(ExplicitStageStep::Edge { edge_idx, next_sid }) = stage_steps[j][cur] {
                labels.push(graph.edges[cur][edge_idx].0.clone());
                cur = next_sid;
            }
            if j + 1 < k {
                let mut guard_steps = 0usize;
                while !can_finish[j + 1][cur] && guard_steps <= n {
                    let Some((eidx, nxt)) = to_next_stage[j][cur] else {
                        break;
                    };
                    labels.push(graph.edges[cur][eidx].0.clone());
                    cur = nxt;
                    guard_steps += 1;
                }
            }
        }
        // Hard-Core Invariant I5 / I-Build2: independently replay witness from build root.
        let verified = replay_trace_from(prog, &graph.states[root_sid], &labels)
            .is_ok_and(|(_, viol)| viol.is_none());
        let witness_trace = if verified {
            labels.iter().map(|l| prog.format_label(l)).collect()
        } else {
            Vec::new()
        };
        return BuildChainResult {
            chain_name: chain.name.clone(),
            auto_detected: chain.auto_detected,
            stages: stage_labels,
            verdict: ChainVerdict::Satisfiable,
            failing_stage: None,
            detail: format!(
                "chain '{}' is satisfiable in build '{build_name}' ({} step(s))",
                chain.name,
                witness_trace.len()
            ),
            witness_trace,
        };
    }

    if graph.truncated {
        return BuildChainResult {
            chain_name: chain.name.clone(),
            auto_detected: chain.auto_detected,
            stages: stage_labels,
            verdict: ChainVerdict::BoundedUnknown,
            failing_stage: None,
            detail: format!(
                "exploration truncated at {} states in build '{build_name}' before proving or refuting chain '{}'",
                graph.states.len(),
                chain.name
            ),
            witness_trace: Vec::new(),
        };
    }

    // Diagnose exact failing stage.
    for j in 0..k {
        if !stage_reached[j].iter().any(|&b| b) {
            return BuildChainResult {
                chain_name: chain.name.clone(),
                auto_detected: chain.auto_detected,
                stages: stage_labels.clone(),
                verdict: ChainVerdict::Unsatisfiable,
                failing_stage: Some(j),
                detail: format!(
                    "stage {} ('{}') is never reachable in build '{build_name}'",
                    j + 1,
                    stage_labels[j]
                ),
                witness_trace: Vec::new(),
            };
        }
    }
    let fail_idx = (0..k.saturating_sub(1))
        .rev()
        .find(|&j| stage_reached[j].iter().any(|&b| b) && !can_finish[j].iter().any(|&b| b))
        .unwrap_or(0);
    BuildChainResult {
        chain_name: chain.name.clone(),
        auto_detected: chain.auto_detected,
        stages: stage_labels.clone(),
        verdict: ChainVerdict::Unsatisfiable,
        failing_stage: Some(fail_idx),
        detail: format!(
            "stage {} ('{}') is reachable, but stage {} ('{}') is temporally unreachable afterwards in build '{build_name}'",
            fail_idx + 1,
            stage_labels[fail_idx],
            fail_idx + 2,
            stage_labels[fail_idx + 1]
        ),
        witness_trace: Vec::new(),
    }
}

pub(crate) fn assemble_build_audit_report(
    prog: &CompiledProgram,
    backend: &str,
    builds: Vec<BuildProfileReport>,
    endings: &[(String, IrExpr)],
    chains: &[AuditChainSpec],
) -> BuildAuditReport {
    let any_truncated = builds.iter().any(|b| b.truncated);

    // 1. Passive / anti-passive coverage across builds
    let mut passive_coverage = Vec::with_capacity(prog.passive_checks.len());
    let mut unreachable_passives = Vec::new();
    let mut unreachable_antipassives = Vec::new();
    for p in &prog.passive_checks {
        let mut hit_builds: Vec<String> = Vec::new();
        for b in &builds {
            if b.reachable_passive_ids.contains(&p.id) {
                hit_builds.push(b.name.clone());
            }
        }
        let verdict = if !hit_builds.is_empty() {
            BuildCoverageVerdict::Reachable
        } else if any_truncated {
            BuildCoverageVerdict::BoundedUnknown
        } else {
            BuildCoverageVerdict::Unreachable
        };
        let build_exclusive = if hit_builds.len() == 1 && builds.len() > 1 {
            Some(hit_builds[0].clone())
        } else {
            None
        };
        let node_name = prog
            .nodes
            .get(p.node_id as usize)
            .map(|n| n.title.clone())
            .unwrap_or_else(|| format!("node#{}", p.node_id));
        if verdict == BuildCoverageVerdict::Unreachable {
            match p.kind {
                PassiveCheckKind::Passive => unreachable_passives.push(p.name.clone()),
                PassiveCheckKind::AntiPassive => unreachable_antipassives.push(p.name.clone()),
            }
        }
        passive_coverage.push(PassiveCoverageSummary {
            id: p.id,
            name: p.name.clone(),
            kind: p.kind,
            node: node_name,
            guard: render_expr(prog, &p.guard),
            reachable_in_builds: hit_builds,
            verdict,
            build_exclusive,
        });
    }

    // 2. Ending reachability parity gaps
    let mut ending_parity_gaps = Vec::new();
    for (ei, (ename, _)) in endings.iter().enumerate() {
        let mut reachable_in = Vec::new();
        let mut unreachable_in = Vec::new();
        for b in &builds {
            if let Some(es) = b.endings.get(ei) {
                match es.verdict {
                    BuildCoverageVerdict::Reachable => reachable_in.push(b.name.clone()),
                    BuildCoverageVerdict::Unreachable => unreachable_in.push(b.name.clone()),
                    BuildCoverageVerdict::BoundedUnknown => {}
                }
            }
        }
        if !reachable_in.is_empty() && !unreachable_in.is_empty() {
            ending_parity_gaps.push(EndingParityGap {
                ending_name: ename.clone(),
                reachable_in,
                unreachable_in,
            });
        }
    }

    // 3. Aggregate chain satisfiability across builds
    let mut chain_summaries = Vec::with_capacity(chains.len());
    let mut unsatisfiable_chains = Vec::new();
    for (ci, c) in chains.iter().enumerate() {
        let mut sat_in = Vec::new();
        let mut unsat_in = Vec::new();
        let mut unknown_in = Vec::new();
        for b in &builds {
            if let Some(res) = b.chains.get(ci) {
                match res.verdict {
                    ChainVerdict::Satisfiable => sat_in.push(b.name.clone()),
                    ChainVerdict::Unsatisfiable => unsat_in.push(b.name.clone()),
                    ChainVerdict::BoundedUnknown => unknown_in.push(b.name.clone()),
                }
            }
        }
        let verdict = if !sat_in.is_empty() {
            ChainVerdict::Satisfiable
        } else if !unknown_in.is_empty() {
            ChainVerdict::BoundedUnknown
        } else {
            ChainVerdict::Unsatisfiable
        };
        let detail = match verdict {
            ChainVerdict::Satisfiable => format!(
                "satisfiable in {} of {} build(s): {}",
                sat_in.len(),
                builds.len(),
                sat_in.join(", ")
            ),
            ChainVerdict::BoundedUnknown => format!(
                "inconclusive (truncated) in build(s): {}",
                unknown_in.join(", ")
            ),
            ChainVerdict::Unsatisfiable => {
                unsatisfiable_chains.push(c.name.clone());
                format!(
                    "unsatisfiable across all {} legal build(s)",
                    builds.len()
                )
            }
        };
        let stage_labels: Vec<String> = c.stages.iter().map(|s| stage_label(prog, s)).collect();
        chain_summaries.push(ChainAggregateSummary {
            chain_name: c.name.clone(),
            auto_detected: c.auto_detected,
            stages: stage_labels,
            verdict,
            satisfiable_in_builds: sat_in,
            unsatisfiable_in_builds: unsat_in,
            detail,
        });
    }

    BuildAuditReport {
        backend: backend.to_string(),
        truncated: any_truncated,
        builds,
        passive_coverage,
        unreachable_passives,
        unreachable_antipassives,
        ending_parity_gaps,
        chains: chain_summaries,
        unsatisfiable_chains,
    }
}

/// Runs the explicit-BFS `jaquay builds` audit partitioned by starting build profile.
pub fn audit_builds_explicit(prog: &CompiledProgram, cfg: BuildAuditConfig) -> BuildAuditReport {
    let partitions = resolve_build_partitions(prog);
    let endings = collect_audit_endings(prog, &cfg.extra_endings);
    let chains = collect_audit_chains(prog);
    let ambient_node_ids: Vec<u16> = prog
        .nodes
        .iter()
        .filter(|n| n.ambient && n.location.is_some())
        .map(|n| n.id)
        .collect();

    let mut build_reports = Vec::with_capacity(partitions.len());
    for (bname, roots) in partitions {
        let initial_state_count = roots.len();
        let (graph, _cov) = StateGraph::explore_with_options_inner(
            prog,
            roots,
            CheckOptions {
                max_states: cfg.max_states,
                use_por: false,
                use_symmetry: false,
            },
        );
        let n = graph.states.len();
        let num_p = prog.passive_checks.len();
        let mut ambient_passives: Vec<Vec<bool>> = vec![vec![false; n]; num_p];
        let mut edge_passives: Vec<Vec<(usize, usize, usize)>> = vec![Vec::new(); num_p];
        let mut hit_passive = vec![false; num_p];

        if num_p > 0 {
            for (sid, st) in graph.states.iter().enumerate() {
                if st.dialogue.is_none() {
                    for &anid in &ambient_node_ids {
                        for pid in passives_fired_by_ambient(prog, st, anid) {
                            ambient_passives[pid as usize][sid] = true;
                            hit_passive[pid as usize] = true;
                        }
                    }
                }
                for (eidx, (lbl, nxt)) in graph.edges[sid].iter().enumerate() {
                    if matches!(
                        lbl,
                        TransitionLabel::EnterDialogue { .. }
                            | TransitionLabel::ChooseDialogue { .. }
                    ) {
                        for pid in passives_fired_by_dialogue_step(prog, st, lbl) {
                            edge_passives[pid as usize].push((sid, eidx, *nxt));
                            hit_passive[pid as usize] = true;
                        }
                    }
                }
            }
        }

        let mut reachable_passive_ids = Vec::new();
        let mut reachable_passive_names = Vec::new();
        let mut reachable_antipassive_names = Vec::new();
        for p in &prog.passive_checks {
            if hit_passive[p.id as usize] {
                reachable_passive_ids.push(p.id);
                match p.kind {
                    PassiveCheckKind::Passive => reachable_passive_names.push(p.name.clone()),
                    PassiveCheckKind::AntiPassive => {
                        reachable_antipassive_names.push(p.name.clone())
                    }
                }
            }
        }

        let mut nav_cache: Vec<Option<Vec<BitSet256>>> = vec![None; n];
        let mut ending_statuses = Vec::with_capacity(endings.len());
        for (ename, eexpr) in &endings {
            let uses_nav = expr_uses_nav(eexpr);
            let reached = (0..n).any(|s| {
                eval_bool_cached(prog, &graph, s, eexpr, uses_nav, &mut nav_cache)
            });
            let verdict = if reached {
                BuildCoverageVerdict::Reachable
            } else if graph.truncated {
                BuildCoverageVerdict::BoundedUnknown
            } else {
                BuildCoverageVerdict::Unreachable
            };
            ending_statuses.push(BuildEndingStatus {
                name: ename.clone(),
                verdict,
            });
        }

        let mut chain_results = Vec::with_capacity(chains.len());
        for chain in &chains {
            chain_results.push(eval_chain_explicit(
                prog,
                &graph,
                &bname,
                chain,
                &ambient_passives,
                &edge_passives,
                &mut nav_cache,
            ));
        }

        build_reports.push(BuildProfileReport {
            name: bname,
            initial_state_count,
            reachable_states: n as u128,
            truncated: graph.truncated,
            reachable_passive_count: reachable_passive_names.len(),
            reachable_antipassive_count: reachable_antipassive_names.len(),
            reachable_passive_ids,
            reachable_passive_names,
            reachable_antipassive_names,
            endings: ending_statuses,
            chains: chain_results,
        });
    }

    assemble_build_audit_report(prog, "explicit", build_reports, &endings, &chains)
}

/// Runs the exact symbolic ROBBD `jaquay builds --symbolic` audit partitioned by starting build profile.
pub fn audit_builds_symbolic(
    prog: &CompiledProgram,
    sym_cfg: SymbolicConfig,
    extra_endings: &[(String, IrExpr)],
) -> Result<BuildAuditReport, SymbolicError> {
    audit_builds_symbolic_inner(prog, sym_cfg, extra_endings)
}



/// Exact symbolic ROBBD implementation of `jaquay builds --symbolic` (Invariant I-Build3).
fn audit_builds_symbolic_inner(
    prog: &CompiledProgram,
    cfg: SymbolicConfig,
    extra_endings: &[(String, IrExpr)],
) -> Result<BuildAuditReport, SymbolicError> {
    use crate::bdd::{Bdd, FALSE, SymbolicModel};

    let mut model = SymbolicModel::build(prog, cfg)?;
    let (reached_all, _) = model.compute_reachable()?;
    // Populate ambient passive guards over `reached_all`; intersecting with `reached_b` stays exact
    // because ambient nodes are read-only and `reached_b ⊆ reached_all`.
    let _ = model.verify_ambient_nodes_symbolic(reached_all)?;

    let partitions = resolve_build_partitions(prog);
    let endings = collect_audit_endings(prog, extra_endings);
    let chains = collect_audit_chains(prog);
    let ambient_node_ids: Vec<u16> = prog
        .nodes
        .iter()
        .filter(|n| n.ambient && n.location.is_some())
        .map(|n| n.id)
        .collect();

    let mut ending_bdds = Vec::with_capacity(endings.len());
    for (_, eexpr) in &endings {
        ending_bdds.push(model.eval_state_pred(eexpr)?);
    }

    let mut build_reports = Vec::with_capacity(partitions.len());
    for (bname, roots) in partitions {
        let initial_state_count = roots.len();
        let mut init_b = FALSE;
        for st in &roots {
            let enc = model.encode_concrete_state(st)?;
            init_b = model.mgr.or(init_b, enc)?;
        }
        let (reached_b, layers_b) = model.compute_reachable_from(init_b)?;
        let (approx_cnt, exact_cnt) = model.mgr.sat_count_curr(reached_b, model.num_state_bits);
        let reachable_states = exact_cnt.unwrap_or(approx_cnt as u128);

        // Per-build passive/anti-passive reachability
        let mut reachable_passive_ids = Vec::new();
        let mut reachable_passive_names = Vec::new();
        let mut reachable_antipassive_names = Vec::new();
        for p in &prog.passive_checks {
            let guard = model.passive_guards[p.id as usize];
            let hit = model.mgr.and(reached_b, guard)?;
            if hit != FALSE {
                reachable_passive_ids.push(p.id);
                match p.kind {
                    jaquay_lang::PassiveCheckKind::Passive => {
                        reachable_passive_names.push(p.name.clone())
                    }
                    jaquay_lang::PassiveCheckKind::AntiPassive => {
                        reachable_antipassive_names.push(p.name.clone())
                    }
                }
            }
        }

        // Per-build ending reachability
        let mut ending_statuses = Vec::with_capacity(endings.len());
        for ((ename, _), &ebdd) in endings.iter().zip(ending_bdds.iter()) {
            let hit = model.mgr.and(reached_b, ebdd)?;
            let verdict = if hit != FALSE {
                BuildCoverageVerdict::Reachable
            } else {
                BuildCoverageVerdict::Unreachable
            };
            ending_statuses.push(BuildEndingStatus {
                name: ename.clone(),
                verdict,
            });
        }

        // Per-build temporal chain satisfiability: `EF(S_0 && EF(S_1 && ...))`
        let mut chain_results = Vec::with_capacity(chains.len());
        for chain in &chains {
            let k = chain.stages.len();
            let stage_labels: Vec<String> =
                chain.stages.iter().map(|s| stage_label(prog, s)).collect();
            let mut stage_reached = vec![FALSE; k];
            let mut can_finish = vec![FALSE; k];
            let mut after_ok_bdds = vec![FALSE; k];
            let mut ef_layers: Vec<Vec<Bdd>> = vec![Vec::new(); k];

            for j in (0..k).rev() {
                let after_ok = if j + 1 == k {
                    reached_b
                } else {
                    let (ef_u, layers) = model.ef_restricted_layers(can_finish[j + 1], reached_b)?;
                    ef_layers[j] = layers;
                    ef_u
                };
                after_ok_bdds[j] = after_ok;
                match &chain.stages[j] {
                    jaquay_ir::IrChainStage::StatePred { expr, .. } => {
                        let pred = model.eval_state_pred(expr)?;
                        let hit = model.mgr.and(reached_b, pred)?;
                        stage_reached[j] = hit;
                        can_finish[j] = model.mgr.and(hit, after_ok)?;
                    }
                    jaquay_ir::IrChainStage::PassiveCheck { passive_ids, .. } => {
                        let mut hit_any = FALSE;
                        let mut ok_any = FALSE;
                        for &pid in passive_ids {
                            let pid_idx = pid as usize;
                            let g_all = model.passive_guards[pid_idx];
                            let h = model.mgr.and(reached_b, g_all)?;
                            hit_any = model.mgr.or(hit_any, h)?;

                            // Ambient firing: post-state == pre-state
                            let g_amb = model.ambient_passive_guards[pid_idx];
                            let amb_r = model.mgr.and(reached_b, g_amb)?;
                            let amb_ok = model.mgr.and(amb_r, after_ok)?;
                            ok_any = model.mgr.or(ok_any, amb_ok)?;

                            // Non-ambient dialogue step firing: pre-image via firing partitions
                            let part_ids = model.passive_trans[pid_idx].clone();
                            if !part_ids.is_empty() {
                                let pre_step =
                                    model.pre_image_partition_indices(&part_ids, after_ok)?;
                                let step_ok = model.mgr.and(reached_b, pre_step)?;
                                ok_any = model.mgr.or(ok_any, step_ok)?;
                            }
                        }
                        stage_reached[j] = hit_any;
                        can_finish[j] = ok_any;
                    }
                }
            }

            if can_finish[0] != FALSE {
                let (_root_st, labels) = model.extract_chain_witness(
                    &roots,
                    &layers_b,
                    &ambient_node_ids,
                    &chain.stages,
                    &can_finish,
                    &after_ok_bdds,
                    &ef_layers,
                )?;
                let witness_trace: Vec<String> =
                    labels.iter().map(|l| prog.format_label(l)).collect();
                chain_results.push(BuildChainResult {
                    chain_name: chain.name.clone(),
                    auto_detected: chain.auto_detected,
                    stages: stage_labels,
                    verdict: ChainVerdict::Satisfiable,
                    failing_stage: None,
                    detail: format!(
                        "chain '{}' is satisfiable in build '{bname}' ({} step(s), symbolic ROBBD)",
                        chain.name,
                        witness_trace.len()
                    ),
                    witness_trace,
                });
            } else {
                let mut failing_stage = None;
                let mut detail = String::new();
                for j in 0..k {
                    if stage_reached[j] == FALSE {
                        failing_stage = Some(j);
                        detail = format!(
                            "stage {} ('{}') is never reachable in build '{bname}' (symbolic ROBBD)",
                            j + 1,
                            stage_labels[j]
                        );
                        break;
                    }
                }
                if failing_stage.is_none() {
                    let fail_idx = (0..k.saturating_sub(1))
                        .rev()
                        .find(|&j| stage_reached[j] != FALSE && can_finish[j] == FALSE)
                        .unwrap_or(0);
                    failing_stage = Some(fail_idx);
                    detail = format!(
                        "stage {} ('{}') is reachable, but stage {} ('{}') is temporally unreachable afterwards in build '{bname}' (symbolic ROBBD)",
                        fail_idx + 1,
                        stage_labels[fail_idx],
                        fail_idx + 2,
                        stage_labels[fail_idx + 1]
                    );
                }
                chain_results.push(BuildChainResult {
                    chain_name: chain.name.clone(),
                    auto_detected: chain.auto_detected,
                    stages: stage_labels,
                    verdict: ChainVerdict::Unsatisfiable,
                    failing_stage,
                    detail,
                    witness_trace: Vec::new(),
                });
            }
        }

        build_reports.push(BuildProfileReport {
            name: bname,
            initial_state_count,
            reachable_states,
            truncated: false,
            reachable_passive_count: reachable_passive_names.len(),
            reachable_antipassive_count: reachable_antipassive_names.len(),
            reachable_passive_ids,
            reachable_passive_names,
            reachable_antipassive_names,
            endings: ending_statuses,
            chains: chain_results,
        });
    }

    Ok(assemble_build_audit_report(
        prog,
        "symbolic",
        build_reports,
        &endings,
        &chains,
    ))
}
