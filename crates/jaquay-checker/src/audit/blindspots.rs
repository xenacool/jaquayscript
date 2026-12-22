//! Reaction blindspot & wildcard-pressure audit (`jaquay blindspots` / `jaquay stats --coverage`,
//! Issue #16).
//!
//! Automatically identifies pockets of reachable state space that dialogue nodes and `<<match>>`
//! reaction tables currently ignore, absorb into wildcard/default arms, or rarely hit:
//!
//! 1. **Unused active variables** per region and per dialogue node (regular + `ambient`): variables
//!    taking `>= 2` distinct reachable values while absent from the sound static read-mask of all
//!    reachable guards, expressions, interpolations, checks, and actions there.
//! 2. **Wildcard absorption (`wildcard_pressure`)**: for every `IrReactionTable`, computes exact
//!    first-hit policy probability mass across all reachable scrutinee tuples via a single-pass
//!    absorbing forward solver (with `Prob0` pruning and sound `[lo, hi]` residual bounds),
//!    quantifies specialized vs. partial-wildcard vs. default/full-wildcard absorption, and emits
//!    top-`K` unspecialized tuples with `jaquay_ir::replay_trace`-verified minimal witness traces
//!    and parse-valid copy-paste arm skeletons.
//! 3. **Wasted narrative entropy**: exact conditional Shannon entropy
//!    `H(S | A) = H(S) - H(A) >= 0` for each reaction table and unobserved world-state entropy
//!    `H(W | W_obs) = H(W) - H(W_obs) >= 0` for each dialogue node.
//! 4. **Surprising / rare-but-reachable combinations**: low-PMI anti-correlated pairs
//!    (`PMI(x, y) <= -0.5` bits) and rare-but-reachable pairs (`P_policy <= 0.05` with
//!    `P_mdp_max > 0`) at the target scope, each with a verified minimal witness trace.

use crate::stats::{MdpModel, PolicyKind, ProbInterval};
use crate::{CheckOptions, NavCache, StateGraph, TraceStep, eval_expr_on_cached};
use jaquay_ir::{
    BitSet256, CompiledProgram, IrExpr, IrType, TransitionLabel, Value, expr_uses_nav,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// Configuration for the reaction blindspot & wildcard-pressure audit.
#[derive(Debug, Clone, Copy)]
pub struct BlindspotConfig {
    pub max_states: usize,
    pub epsilon: f64,
    pub max_iters: usize,
    pub policy: PolicyKind,
    /// Maximum number of absorbed tuples per table and surprising combinations to include.
    pub top_k: usize,
    /// PMI threshold (in bits, typically negative) below which a reachable pair is flagged.
    pub pmi_threshold_bits: f64,
    /// Policy-mass threshold below which a reachable pair (with `>= 2` distinct pairs) is flagged.
    pub rare_mass_threshold: f64,
}

impl Default for BlindspotConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            epsilon: 1e-9,
            max_iters: 100_000,
            policy: PolicyKind::Uniform,
            top_k: 5,
            pmi_threshold_bits: -0.5,
            rare_mass_threshold: 0.05,
        }
    }
}

/// One state variable that varies (`>= 2` distinct reachable values) without being observed.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct UnusedVarFinding {
    pub var_name: String,
    pub distinct_values: usize,
    pub sample_values: Vec<String>,
}

/// Per-region reactivity blindspot summary.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegionBlindspot {
    pub region: String,
    pub reachable_states: usize,
    pub active_var_count: usize,
    pub observed_active_var_count: usize,
    pub unused_active_vars: Vec<UnusedVarFinding>,
}

/// Per-dialogue-node (regular or `ambient`) reactivity blindspot & unobserved entropy summary.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NodeBlindspot {
    pub node: String,
    pub ambient: bool,
    pub location: Option<String>,
    pub reachable_entry_states: usize,
    pub entry_hit_mass: ProbInterval,
    pub world_entropy_bits: f64,
    pub observed_entropy_bits: f64,
    pub unobserved_entropy_bits: f64,
    pub unused_active_vars: Vec<UnusedVarFinding>,
}

/// A reachable scrutinee tuple absorbed by a wildcard or `<<default>>` / `_ =>` arm.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AbsorbedTuple {
    pub tuple: Vec<String>,
    /// Either `"default"` (for `<<default>>` / `_ =>`) or the matching wildcard arm's pattern label.
    pub absorbed_by: String,
    pub policy_mass: ProbInterval,
    /// Share of the table's total policy hit mass (`Q_T(t) / P_hit(T)`).
    pub conditional_share: f64,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    /// Parse-valid copy-paste JaquayScript arm skeleton (`<<case ...>>` or `... => { }`).
    pub skeleton: String,
}

/// Wildcard-pressure & Shannon wasted-entropy audit for one `IrReactionTable`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WildcardTableAudit {
    pub table_id: u16,
    pub table_name: String,
    pub node_title: Option<String>,
    pub ambient: bool,
    pub has_default: bool,
    pub exhaustive_reachable: bool,
    pub total_reachable_tuples: usize,
    pub specialized_tuple_count: usize,
    pub partial_wildcard_tuple_count: usize,
    pub default_absorbed_count: usize,
    pub wildcard_absorbed_count: usize,
    pub total_hit_mass: ProbInterval,
    pub specialized_mass: ProbInterval,
    pub partial_wildcard_mass: ProbInterval,
    pub default_absorbed_mass: ProbInterval,
    pub wildcard_absorbed_mass: ProbInterval,
    /// Fraction of hit mass absorbed by default + wildcard arms (`0.0` if unreachable).
    pub wildcard_pressure_ratio: f64,
    /// `H(S)`: Shannon entropy (bits) of the conditional scrutinee tuple distribution on hit.
    pub state_entropy_bits: f64,
    /// `H(A)`: Shannon entropy (bits) of the selected reaction arm distribution on hit.
    pub arm_entropy_bits: f64,
    /// `H(S | A) = H(S) - H(A) >= 0`: narrative information lost by arm collapse.
    pub wasted_entropy_bits: f64,
    pub top_absorbed: Vec<AbsorbedTuple>,
}

/// A rare-but-reachable or low-PMI (anti-correlated) pair of variable values at the target scope.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SurprisingCombo {
    pub var_a: String,
    pub val_a: String,
    pub var_b: String,
    pub val_b: String,
    /// Conditional joint probability `P(A=a, B=b | scope)` under policy.
    pub joint_policy_prob: f64,
    pub marginal_a_prob: f64,
    pub marginal_b_prob: f64,
    /// `log2(P(a, b) / (P(a) * P(b)))`; `None` represents `-inf` (`P(a, b) == 0` under policy while MDP-reachable).
    pub pmi_bits: Option<f64>,
    pub mdp_max_prob: ProbInterval,
    pub reason: String,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

/// Companion/party interjection reachability & hit-mass audit entry in [`BlindspotReport`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InterjectionBlindspot {
    pub interjection_id: u16,
    pub actor: String,
    pub node: String,
    pub ambient: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot: Option<String>,
    pub guard: String,
    pub dead: bool,
    pub firing_states: usize,
    pub hit_mass: ProbInterval,
}

/// Full deterministic reaction blindspot & wildcard-pressure report (`jaquay blindspots`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BlindspotReport {
    pub states_explored: usize,
    pub truncated: bool,
    pub policy: PolicyKind,
    pub epsilon: f64,
    pub scope_label: Option<String>,
    pub region_blindspots: Vec<RegionBlindspot>,
    pub node_blindspots: Vec<NodeBlindspot>,
    pub wildcard_tables: Vec<WildcardTableAudit>,
    pub surprising_combinations: Vec<SurprisingCombo>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub surprising_scope_note: Option<String>,
    /// Reachability and hit-mass audit for declared companion interjection hooks.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub interjection_blindspots: Vec<InterjectionBlindspot>,
    /// World-phase mutation & cosmetic-only phase boundary audit for declared `phase` variables.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub phase_audits: Vec<crate::phases::PhaseMutationAudit>,
    /// Consequence-depth audit for convergence/choice-mutated variables (Issue #28).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub consequence_depth: Vec<crate::consequence::ConsequenceDepthEntry>,
    /// Host-effect (`<<emit>>`) collapse ratio audit for each `<<match>>` reaction table (Issue #28).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub emit_collapse: Vec<crate::consequence::EmitCollapseAudit>,
}


use crate::shared::{
    ArmOutcome, ambient_node_matches_state, classify_tuple_outcome, collect_action_reads,
    collect_node_reads, dialogue_table_trigger_points, eval_table_tuple, find_owning_action_id,
    verify_witness,
};

// ---------------------------------------------------------------------------
// 2. Single-Pass Exact Forward Absorption Solvers (Invariant B2)
// ---------------------------------------------------------------------------

/// Computes simultaneous sound first-hit probability intervals `[lo, hi]` for every key `k`
/// across absorbing states (`absorbing_key[s] == Some(k)`), plus total hit mass `[sum_lo, sum_lo + rem]`.
fn forward_state_absorption<K: Ord + Clone>(
    dtmc: &MdpModel,
    absorbing_key: &[Option<K>],
    eps: f64,
    max_iters: usize,
) -> (BTreeMap<K, ProbInterval>, ProbInterval, f64) {
    let n = dtmc.num_states;
    assert_eq!(absorbing_key.len(), n);
    if dtmc.init_states.is_empty() {
        return (BTreeMap::new(), ProbInterval::ZERO, 0.0);
    }

    // Build reverse adjacency on non-absorbing transitions to prune Prob0 exactly.
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (s, abs_key) in absorbing_key.iter().enumerate() {
        if abs_key.is_some() {
            continue;
        }
        if let Some(act) = dtmc.actions[s].first() {
            for &(t, p) in &act.transitions {
                if p > 0.0 {
                    rev[t].push(s);
                }
            }
        }
    }

    let mut can_reach = vec![false; n];
    let mut q = VecDeque::new();
    for s in 0..n {
        if absorbing_key[s].is_some() {
            can_reach[s] = true;
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for &p in &rev[u] {
            if !can_reach[p] {
                can_reach[p] = true;
                q.push_back(p);
            }
        }
    }

    let active: Vec<bool> = (0..n)
        .map(|s| can_reach[s] && absorbing_key[s].is_none())
        .collect();

    let mut mu = vec![0.0f64; n];
    let mut acc: BTreeMap<K, f64> = BTreeMap::new();
    let init_w = 1.0 / (dtmc.init_states.len() as f64);
    for &r in &dtmc.init_states {
        if let Some(k) = &absorbing_key[r] {
            *acc.entry(k.clone()).or_insert(0.0) += init_w;
        } else if active[r] {
            mu[r] += init_w;
        }
    }

    let mut rem: f64 = mu.iter().sum();
    for _ in 0..max_iters {
        if rem <= eps {
            break;
        }
        let mut mu_next = vec![0.0f64; n];
        for (s, &ms) in mu.iter().enumerate() {
            if ms <= 0.0 {
                continue;
            }
            if let Some(act) = dtmc.actions[s].first() {
                for &(t, p) in &act.transitions {
                    if let Some(k) = &absorbing_key[t] {
                        *acc.entry(k.clone()).or_insert(0.0) += ms * p;
                    } else if active[t] {
                        mu_next[t] += ms * p;
                    }
                }
            }
        }
        mu = mu_next;
        rem = mu.iter().sum();
    }

    rem = rem.max(0.0);
    let mut sum_lo = 0.0f64;
    let mut out = BTreeMap::new();
    for (k, lo) in acc {
        sum_lo += lo;
        out.insert(k, ProbInterval::new(lo, lo + rem));
    }
    let total = ProbInterval::new(sum_lo, sum_lo + rem);
    (out, total, rem)
}

/// Computes simultaneous sound first-hit probability intervals `[lo, hi]` for every key `k`
/// across absorbing player actions `absorb_action(sid, &act.key) -> Option<K>` under `policy`.
fn forward_edge_absorption<K, F>(
    mdp: &MdpModel,
    policy: PolicyKind,
    mut absorb_action: F,
    eps: f64,
    max_iters: usize,
) -> (BTreeMap<K, ProbInterval>, ProbInterval, f64)
where
    K: Ord + Clone,
    F: FnMut(usize, &crate::PlayerActionKey) -> Option<K>,
{
    let n = mdp.num_states;
    if mdp.init_states.is_empty() {
        return (BTreeMap::new(), ProbInterval::ZERO, 0.0);
    }

    // Per-state split into absorbing `(key, prob)` transitions and continuing `(next_s, prob)` transitions.
    let mut abs_trans: Vec<Vec<(K, f64)>> = vec![Vec::new(); n];
    let mut cont_trans: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n];
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];

    for sid in 0..n {
        let chosen = mdp.policy_action_weights(sid, policy);
        if chosen.is_empty() {
            continue;
        }
        let mut abs_map: BTreeMap<K, f64> = BTreeMap::new();
        let mut cont_map: BTreeMap<usize, f64> = BTreeMap::new();
        for (act, w_act) in chosen {
            if let Some(k) = absorb_action(sid, &act.key) {
                let p_sum: f64 = act.transitions.iter().map(|&(_, p)| p).sum();
                if p_sum > 0.0 {
                    *abs_map.entry(k).or_insert(0.0) += w_act * p_sum;
                }
            } else {
                for &(tgt, p) in &act.transitions {
                    if p > 0.0 {
                        *cont_map.entry(tgt).or_insert(0.0) += w_act * p;
                    }
                }
            }
        }
        abs_trans[sid] = abs_map.into_iter().collect();
        for (tgt, p) in cont_map {
            if p > 0.0 {
                cont_trans[sid].push((tgt, p));
                rev[tgt].push(sid);
            }
        }
    }

    // Exact backward reachability to identify states that can reach any absorbing edge (prune Prob0).
    let mut active = vec![false; n];
    let mut q = VecDeque::new();
    for s in 0..n {
        if !abs_trans[s].is_empty() {
            active[s] = true;
            q.push_back(s);
        }
    }
    while let Some(u) = q.pop_front() {
        for &p in &rev[u] {
            if !active[p] {
                active[p] = true;
                q.push_back(p);
            }
        }
    }

    let mut mu = vec![0.0f64; n];
    let init_w = 1.0 / (mdp.init_states.len() as f64);
    for &r in &mdp.init_states {
        if active[r] {
            mu[r] += init_w;
        }
    }

    let mut acc: BTreeMap<K, f64> = BTreeMap::new();
    let mut rem: f64 = mu.iter().sum();
    for _ in 0..max_iters {
        if rem <= eps {
            break;
        }
        let mut mu_next = vec![0.0f64; n];
        for (s, &ms) in mu.iter().enumerate() {
            if ms <= 0.0 {
                continue;
            }
            for (k, p) in &abs_trans[s] {
                *acc.entry(k.clone()).or_insert(0.0) += ms * p;
            }
            for &(t, p) in &cont_trans[s] {
                if active[t] {
                    mu_next[t] += ms * p;
                }
            }
        }
        mu = mu_next;
        rem = mu.iter().sum();
    }

    rem = rem.max(0.0);
    let mut sum_lo = 0.0f64;
    let mut out = BTreeMap::new();
    for (k, lo) in acc {
        sum_lo += lo;
        out.insert(k, ProbInterval::new(lo, lo + rem));
    }
    let total = ProbInterval::new(sum_lo, sum_lo + rem);
    (out, total, rem)
}


fn shannon_entropy_bits<I: IntoIterator<Item = f64>>(weights: I) -> f64 {
    let vals: Vec<f64> = weights.into_iter().filter(|&w| w > 0.0).collect();
    let total: f64 = vals.iter().sum();
    if total <= 0.0 || vals.len() <= 1 {
        return 0.0;
    }
    let mut h = 0.0f64;
    for w in vals {
        let p = w / total;
        if p > 0.0 {
            h -= p * p.log2();
        }
    }
    h.max(0.0)
}

fn format_arm_skeleton(is_dialogue: bool, tuple: &[String]) -> String {
    let pat = if tuple.len() == 1 {
        tuple[0].clone()
    } else {
        format!("({})", tuple.join(", "))
    };
    if is_dialogue {
        format!("<<case {pat}>>\n    Narrator: \"TODO: react to {pat}\"")
    } else {
        format!("{pat} => {{\n    // TODO: react to {pat}\n}}")
    }
}


// ---------------------------------------------------------------------------
// 4. Main Audit Entrypoint
// ---------------------------------------------------------------------------

/// Runs the full reaction blindspot, wildcard-pressure, entropy, and surprising-combination audit.
///
/// - `scope`: optional `(label, expr)` scoping low-PMI / rare-combination mining (defaults to
///   terminal states if `None`, matching `jaquay stats`).
/// - `var_filter`: optional list of state variable names restricting low-PMI pairwise mining
///   (validates every name upfront and fails closed on unknown variables).
pub fn audit_blindspots(
    prog: &CompiledProgram,
    cfg: BlindspotConfig,
    scope: Option<(&str, &IrExpr)>,
    var_filter: Option<&[String]>,
) -> Result<BlindspotReport, String> {
    // Fail-closed config validation.
    if cfg.max_states == 0 {
        return Err("blindspot config invalid: max_states must be > 0".into());
    }
    if !cfg.epsilon.is_finite() || cfg.epsilon <= 0.0 || cfg.epsilon >= 1.0 {
        return Err("blindspot config invalid: epsilon must be finite in (0, 1)".into());
    }
    if cfg.max_iters == 0 {
        return Err("blindspot config invalid: max_iters must be > 0".into());
    }
    let filtered_var_ids: Option<BTreeSet<u16>> = if let Some(names) = var_filter {
        let mut set = BTreeSet::new();
        for name in names {
            let v = prog
                .vars
                .iter()
                .find(|v| v.name == *name)
                .ok_or_else(|| format!("unknown state variable '{name}'"))?;
            set.insert(v.id);
        }
        Some(set)
    } else {
        None
    };

    // Disable symmetry & POR so per-variable projections, witness traces, and probabilities are exact.
    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    let n = graph.states.len();

    // Invariant B6: Fail closed on truncation — never report partial blindspots or fake 0% mass.
    if graph.truncated {
        let (consequence_depth, emit_collapse) =
            crate::consequence::compute_consequence_and_emit_audits(prog, &graph);
        return Ok(BlindspotReport {
            states_explored: n,
            truncated: true,
            policy: cfg.policy,
            epsilon: cfg.epsilon,
            scope_label: scope.map(|(s, _)| s.to_string()),
            region_blindspots: Vec::new(),
            node_blindspots: Vec::new(),
            wildcard_tables: Vec::new(),
            surprising_combinations: Vec::new(),
            surprising_scope_note: Some(
                "state-space exploration truncated at max_states; blindspot claims withheld (fail-closed)"
                    .into(),
            ),
            interjection_blindspots: Vec::new(),
            phase_audits: Vec::new(),
            consequence_depth,
            emit_collapse,
        });
    }

    let mdp = MdpModel::from_graph(prog, &graph);
    let dtmc = mdp.induce_dtmc(cfg.policy);
    let mut nav_cache = NavCache::new(n, prog.regions.len());

    // Precompute sound static read masks per node and per action.
    let node_read_masks: Vec<BitSet256> = (0..prog.nodes.len())
        .map(|nid| collect_node_reads(prog, nid as u16))
        .collect();
    let action_read_masks: Vec<BitSet256> = prog
        .actions
        .iter()
        .map(|a| {
            let mut m = BitSet256::EMPTY;
            collect_action_reads(a, &mut m);
            m
        })
        .collect();

    // -----------------------------------------------------------------------
    // Part A: Per-region unused active variables (Invariant B1)
    // -----------------------------------------------------------------------
    let mut region_blindspots = Vec::new();
    for (rid, rname) in prog.regions.iter().enumerate() {
        let rid_u16 = rid as u16;
        let mut r_states = Vec::new();
        let mut enabled_actions = BTreeSet::new();
        for (sid, st) in graph.states.iter().enumerate() {
            if st.dialogue.is_none() && jaquay_ir::current_region(prog, st) == Some(rid_u16) {
                r_states.push(sid);
                for (lbl, _) in &graph.edges[sid] {
                    if let TransitionLabel::Action { action_id, .. } = lbl {
                        enabled_actions.insert(*action_id);
                    }
                }
            }
        }
        if r_states.is_empty() {
            continue;
        }

        // Static read mask for region `rid`:
        // - All nodes (regular + ambient) located at `rid`
        // - Outgoing navmap guards from `rid`
        // - Actions enabled at any reachable state in `rid`
        let mut r_read_mask = BitSet256::EMPTY;
        for (nid, node) in prog.nodes.iter().enumerate() {
            if node.location == Some(rid_u16) {
                r_read_mask = r_read_mask.union(node_read_masks[nid]);
            }
        }
        for edge in &prog.nav_edges {
            if edge.from == rid_u16 {
                r_read_mask = r_read_mask.union(edge.guard.read_var_mask());
            }
        }
        for aid in enabled_actions {
            r_read_mask = r_read_mask.union(action_read_masks[aid as usize]);
        }

        let mut active_var_count = 0usize;
        let mut observed_active_var_count = 0usize;
        let mut unused_active_vars = Vec::new();
        for var in &prog.vars {
            if Some(var.id) == prog.loc_var_id {
                continue;
            }
            let mut vals = BTreeSet::new();
            for &sid in &r_states {
                vals.insert(prog.format_value(&var.ty, graph.states[sid].vars[var.id as usize]));
            }
            if vals.len() >= 2 {
                active_var_count += 1;
                if r_read_mask.contains(var.id as u32) {
                    observed_active_var_count += 1;
                } else {
                    unused_active_vars.push(UnusedVarFinding {
                        var_name: var.name.clone(),
                        distinct_values: vals.len(),
                        sample_values: vals.into_iter().take(6).collect(),
                    });
                }
            }
        }
        unused_active_vars.sort_by(|a, b| {
            b.distinct_values
                .cmp(&a.distinct_values)
                .then_with(|| a.var_name.cmp(&b.var_name))
        });

        region_blindspots.push(RegionBlindspot {
            region: rname.clone(),
            reachable_states: r_states.len(),
            active_var_count,
            observed_active_var_count,
            unused_active_vars,
        });
    }
    region_blindspots.sort_by(|a, b| {
        b.unused_active_vars
            .len()
            .cmp(&a.unused_active_vars.len())
            .then_with(|| a.region.cmp(&b.region))
    });

    // -----------------------------------------------------------------------
    // Part B: Per-dialogue-node unused active variables & unobserved entropy
    // -----------------------------------------------------------------------
    let mut node_blindspots = Vec::new();
    for (nid, node) in prog.nodes.iter().enumerate() {
        let nid_u16 = nid as u16;
        let read_mask = node_read_masks[nid];

        let mut entry_states = Vec::new();
        if node.ambient {
            for (sid, st) in graph.states.iter().enumerate() {
                if ambient_node_matches_state(prog, nid_u16, st) {
                    entry_states.push(sid);
                }
            }
        } else {
            let mut enter_pre = Vec::new();
            let mut in_node = Vec::new();
            for (sid, st) in graph.states.iter().enumerate() {
                if st.dialogue.as_ref().is_some_and(|d| d.node_id == nid_u16) {
                    in_node.push(sid);
                }
                if graph.edges[sid].iter().any(|(lbl, _)| {
                    matches!(lbl, TransitionLabel::EnterDialogue { node_id, .. } if *node_id == nid_u16)
                }) {
                    enter_pre.push(sid);
                }
            }
            entry_states = if !enter_pre.is_empty() {
                enter_pre
            } else {
                in_node
            };
        }

        // Collect active non-`loc` variables across entry states.
        let mut active_vars: Vec<u16> = Vec::new();
        let mut unused_active_vars = Vec::new();
        for var in &prog.vars {
            if Some(var.id) == prog.loc_var_id {
                continue;
            }
            let mut vals = BTreeSet::new();
            for &sid in &entry_states {
                vals.insert(prog.format_value(&var.ty, graph.states[sid].vars[var.id as usize]));
            }
            if vals.len() >= 2 {
                active_vars.push(var.id);
                if !read_mask.contains(var.id as u32) {
                    unused_active_vars.push(UnusedVarFinding {
                        var_name: var.name.clone(),
                        distinct_values: vals.len(),
                        sample_values: vals.into_iter().take(6).collect(),
                    });
                }
            }
        }
        unused_active_vars.sort_by(|a, b| {
            b.distinct_values
                .cmp(&a.distinct_values)
                .then_with(|| a.var_name.cmp(&b.var_name))
        });

        // Compute first-hit policy distribution over active-variable tuples at this node.
        let (tuple_dist, entry_hit_mass) = if entry_states.is_empty() {
            (BTreeMap::new(), ProbInterval::ZERO)
        } else {
            let obs_active: Vec<u16> = active_vars
                .iter()
                .copied()
                .filter(|&vid| read_mask.contains(vid as u32))
                .collect();
            let make_key = |sid: usize| -> (Vec<Value>, Vec<Value>) {
                let st = &graph.states[sid];
                let full: Vec<Value> = active_vars.iter().map(|&v| st.vars[v as usize]).collect();
                let obs: Vec<Value> = obs_active.iter().map(|&v| st.vars[v as usize]).collect();
                (full, obs)
            };
            if node.ambient {
                let mut abs_key: Vec<Option<(Vec<Value>, Vec<Value>)>> = vec![None; n];
                for &sid in &entry_states {
                    abs_key[sid] = Some(make_key(sid));
                }
                let (m, tot, _) = forward_state_absorption(&dtmc, &abs_key, cfg.epsilon, cfg.max_iters);
                (m, tot)
            } else {
                let has_enter_edge = entry_states.iter().any(|&sid| {
                    graph.edges[sid].iter().any(|(lbl, _)| {
                        matches!(lbl, TransitionLabel::EnterDialogue { node_id, .. } if *node_id == nid_u16)
                    })
                });
                if has_enter_edge {
                    let (m, tot, _) = forward_edge_absorption(
                        &mdp,
                        cfg.policy,
                        |sid, key| {
                            if matches!(key, crate::PlayerActionKey::EnterDialogue { node_id } if *node_id == nid_u16)
                            {
                                Some(make_key(sid))
                            } else {
                                None
                            }
                        },
                        cfg.epsilon,
                        cfg.max_iters,
                    );
                    (m, tot)
                } else {
                    let mut abs_key: Vec<Option<(Vec<Value>, Vec<Value>)>> = vec![None; n];
                    for &sid in &entry_states {
                        abs_key[sid] = Some(make_key(sid));
                    }
                    let (m, tot, _) =
                        forward_state_absorption(&dtmc, &abs_key, cfg.epsilon, cfg.max_iters);
                    (m, tot)
                }
            }
        };

        let world_entropy_bits = shannon_entropy_bits(tuple_dist.values().map(|iv| iv.lo));
        let mut obs_buckets: BTreeMap<Vec<Value>, f64> = BTreeMap::new();
        for ((_, obs), iv) in &tuple_dist {
            *obs_buckets.entry(obs.clone()).or_insert(0.0) += iv.lo;
        }
        let observed_entropy_bits = shannon_entropy_bits(obs_buckets.values().copied());
        let unobserved_entropy_bits = (world_entropy_bits - observed_entropy_bits).max(0.0);

        node_blindspots.push(NodeBlindspot {
            node: node.title.clone(),
            ambient: node.ambient,
            location: node.location.map(|r| prog.regions[r as usize].clone()),
            reachable_entry_states: entry_states.len(),
            entry_hit_mass,
            world_entropy_bits,
            observed_entropy_bits,
            unobserved_entropy_bits,
            unused_active_vars,
        });
    }
    node_blindspots.sort_by(|a, b| {
        b.unobserved_entropy_bits
            .partial_cmp(&a.unobserved_entropy_bits)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| b.unused_active_vars.len().cmp(&a.unused_active_vars.len()))
            .then_with(|| a.node.cmp(&b.node))
    });

    // -----------------------------------------------------------------------
    // Part C: Reaction Table Wildcard Absorption & Wasted Entropy (B2, B3, B4)
    // -----------------------------------------------------------------------
    let mut wildcard_tables = Vec::with_capacity(prog.reaction_tables.len());
    for table in &prog.reaction_tables {
        let is_dialogue = table.node_id.is_some();
        let node_title = table.node_id.map(|nid| prog.nodes[nid as usize].title.clone());
        let is_ambient = table
            .node_id
            .is_some_and(|nid| prog.nodes[nid as usize].ambient);

        // Map each distinct reachable formatted tuple to (earliest BFS sid, ArmOutcome).
        let mut reachable_tuples: BTreeMap<Vec<String>, (usize, ArmOutcome)> = BTreeMap::new();

        let (tuple_masses, total_hit_mass, rem) = if is_ambient {
            let nid = table.node_id.unwrap();
            let mut abs_key: Vec<Option<Vec<String>>> = vec![None; n];
            for (sid, st) in graph.states.iter().enumerate() {
                if !ambient_node_matches_state(prog, nid, st) {
                    continue;
                }
                if let Some((raw, fmt)) = eval_table_tuple(prog, st, table) {
                    let outcome = classify_tuple_outcome(table, &raw);
                    reachable_tuples.entry(fmt.clone()).or_insert((sid, outcome));
                    abs_key[sid] = Some(fmt);
                }
            }
            forward_state_absorption(&dtmc, &abs_key, cfg.epsilon, cfg.max_iters)
        } else if let Some(nid) = table.node_id {
            let (on_enter, on_choices) = dialogue_table_trigger_points(prog, nid, table.id);
            let mut state_tuple: HashMap<usize, Vec<String>> = HashMap::new();
            for (sid, st) in graph.states.iter().enumerate() {
                let triggers = graph.edges[sid].iter().any(|(lbl, _)| match lbl {
                    TransitionLabel::EnterDialogue { node_id, .. } => on_enter && *node_id == nid,
                    TransitionLabel::ChooseDialogue {
                        node_id,
                        choice_idx,
                        ..
                    } => *node_id == nid && on_choices.contains(choice_idx),
                    _ => false,
                });
                if !triggers {
                    continue;
                }
                if let Some((raw, fmt)) = eval_table_tuple(prog, st, table) {
                    let outcome = classify_tuple_outcome(table, &raw);
                    reachable_tuples.entry(fmt.clone()).or_insert((sid, outcome));
                    state_tuple.insert(sid, fmt);
                }
            }
            forward_edge_absorption(
                &mdp,
                cfg.policy,
                |sid, key| {
                    let matches_key = match key {
                        crate::PlayerActionKey::EnterDialogue { node_id } => {
                            on_enter && *node_id == nid
                        }
                        crate::PlayerActionKey::ChooseDialogue {
                            node_id,
                            choice_idx,
                        } => *node_id == nid && on_choices.contains(choice_idx),
                        _ => false,
                    };
                    if matches_key {
                        state_tuple.get(&sid).cloned()
                    } else {
                        None
                    }
                },
                cfg.epsilon,
                cfg.max_iters,
            )
        } else {
            let owning_aid = find_owning_action_id(prog, table);
            let mut state_tuple: HashMap<usize, Vec<String>> = HashMap::new();
            for (sid, st) in graph.states.iter().enumerate() {
                let triggers = graph.edges[sid].iter().any(|(lbl, _)| {
                    matches!(lbl, TransitionLabel::Action { action_id, .. } if Some(*action_id) == owning_aid)
                });
                if !triggers {
                    continue;
                }
                if let Some((raw, fmt)) = eval_table_tuple(prog, st, table) {
                    let outcome = classify_tuple_outcome(table, &raw);
                    reachable_tuples.entry(fmt.clone()).or_insert((sid, outcome));
                    state_tuple.insert(sid, fmt);
                }
            }
            forward_edge_absorption(
                &mdp,
                cfg.policy,
                |sid, key| {
                    if matches!(key, crate::PlayerActionKey::Action { action_id, .. } if Some(*action_id) == owning_aid)
                    {
                        state_tuple.get(&sid).cloned()
                    } else {
                        None
                    }
                },
                cfg.epsilon,
                cfg.max_iters,
            )
        };

        // Aggregate exact category counts, conserved masses, and arm-level entropy buckets.
        let mut specialized_count = 0usize;
        let mut partial_count = 0usize;
        let mut default_count = 0usize;

        let mut specialized_lo = 0.0f64;
        let mut partial_lo = 0.0f64;
        let mut default_lo = 0.0f64;

        let mut arm_mass_buckets: BTreeMap<ArmOutcome, f64> = BTreeMap::new();
        let mut tuple_weights_for_h: Vec<f64> = Vec::with_capacity(reachable_tuples.len());
        let mut absorbed_candidates: Vec<(Vec<String>, usize, String, ProbInterval)> = Vec::new();

        for (tup, &(sid, outcome)) in &reachable_tuples {
            let iv = tuple_masses.get(tup).copied().unwrap_or(ProbInterval::ZERO);
            let w = iv.lo;
            tuple_weights_for_h.push(w);
            *arm_mass_buckets.entry(outcome).or_insert(0.0) += w;

            match outcome {
                ArmOutcome::Specialized(_) => {
                    specialized_count += 1;
                    specialized_lo += w;
                }
                ArmOutcome::PartialWildcard(arm_idx) => {
                    partial_count += 1;
                    partial_lo += w;
                    absorbed_candidates.push((
                        tup.clone(),
                        sid,
                        table.arms[arm_idx].pattern_label.clone(),
                        iv,
                    ));
                }
                ArmOutcome::FullWildcard(arm_idx) => {
                    default_count += 1;
                    default_lo += w;
                    absorbed_candidates.push((
                        tup.clone(),
                        sid,
                        table.arms[arm_idx].pattern_label.clone(),
                        iv,
                    ));
                }
                ArmOutcome::Default => {
                    default_count += 1;
                    default_lo += w;
                    absorbed_candidates.push((tup.clone(), sid, "default".to_string(), iv));
                }
                ArmOutcome::Uncovered => {}
            }
        }

        let specialized_mass = if specialized_count == 0 {
            ProbInterval::ZERO
        } else {
            ProbInterval::new(specialized_lo, specialized_lo + rem)
        };
        let partial_wildcard_mass = if partial_count == 0 {
            ProbInterval::ZERO
        } else {
            ProbInterval::new(partial_lo, partial_lo + rem)
        };
        let default_absorbed_mass = if default_count == 0 {
            ProbInterval::ZERO
        } else {
            ProbInterval::new(default_lo, default_lo + rem)
        };
        let wildcard_lo = partial_lo + default_lo;
        let wildcard_absorbed_mass = if partial_count + default_count == 0 {
            ProbInterval::ZERO
        } else {
            ProbInterval::new(wildcard_lo, wildcard_lo + rem)
        };

        let hit_denom = total_hit_mass.mid();
        let wildcard_pressure_ratio = if hit_denom > 0.0 {
            (wildcard_absorbed_mass.mid() / hit_denom).clamp(0.0, 1.0)
        } else {
            0.0
        };

        let state_entropy_bits = shannon_entropy_bits(tuple_weights_for_h);
        let arm_entropy_bits = shannon_entropy_bits(arm_mass_buckets.values().copied());
        let wasted_entropy_bits = (state_entropy_bits - arm_entropy_bits).max(0.0);

        // Sort absorbed tuples deterministically: highest policy mass first, then lexicographic tuple.
        absorbed_candidates.sort_by(|a, b| {
            b.3.mid()
                .partial_cmp(&a.3.mid())
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| a.0.cmp(&b.0))
        });

        let mut top_absorbed = Vec::with_capacity(cfg.top_k.min(absorbed_candidates.len()));
        for (tup, sid, absorbed_by, iv) in absorbed_candidates.into_iter().take(cfg.top_k) {
            let (witness_trace, trace_replayed) = verify_witness(prog, &graph, sid);
            let conditional_share = if hit_denom > 0.0 {
                (iv.mid() / hit_denom).clamp(0.0, 1.0)
            } else {
                0.0
            };
            let skeleton = format_arm_skeleton(is_dialogue, &tup);
            top_absorbed.push(AbsorbedTuple {
                tuple: tup,
                absorbed_by,
                policy_mass: iv,
                conditional_share,
                witness_trace,
                trace_replayed,
                skeleton,
            });
        }

        wildcard_tables.push(WildcardTableAudit {
            table_id: table.id,
            table_name: table.name.clone(),
            node_title,
            ambient: is_ambient,
            has_default: table.has_default,
            exhaustive_reachable: table.exhaustive_reachable,
            total_reachable_tuples: reachable_tuples.len(),
            specialized_tuple_count: specialized_count,
            partial_wildcard_tuple_count: partial_count,
            default_absorbed_count: default_count,
            wildcard_absorbed_count: partial_count + default_count,
            total_hit_mass,
            specialized_mass,
            partial_wildcard_mass,
            default_absorbed_mass,
            wildcard_absorbed_mass,
            wildcard_pressure_ratio,
            state_entropy_bits,
            arm_entropy_bits,
            wasted_entropy_bits,
            top_absorbed,
        });
    }
    wildcard_tables.sort_by(|a, b| {
        b.wasted_entropy_bits
            .partial_cmp(&a.wasted_entropy_bits)
            .unwrap_or(std::cmp::Ordering::Equal)
            .then_with(|| {
                b.wildcard_absorbed_mass
                    .mid()
                    .partial_cmp(&a.wildcard_absorbed_mass.mid())
                    .unwrap_or(std::cmp::Ordering::Equal)
            })
            .then_with(|| a.table_id.cmp(&b.table_id))
    });

    // -----------------------------------------------------------------------
    // Part D: Surprising / Low-PMI & Rare-but-Reachable Combinations (B5)
    // -----------------------------------------------------------------------
    let scope_mask: Vec<bool> = match scope {
        Some((_, expr)) => {
            let uses_nav = expr_uses_nav(expr);
            graph
                .states
                .iter()
                .enumerate()
                .map(|(sid, st)| eval_expr_on_cached(prog, st, sid, expr, uses_nav, &mut nav_cache))
                .collect()
        }
        None => (0..n).map(|sid| mdp.actions[sid].is_empty()).collect(),
    };
    let scope_states: Vec<usize> = (0..n).filter(|&s| scope_mask[s]).collect();

    let mut surprising_combinations = Vec::new();
    let mut surprising_scope_note = None;

    if scope_states.is_empty() {
        surprising_scope_note = Some(match scope {
            Some((lbl, _)) => format!("no reachable states satisfy `--when {lbl}`"),
            None => {
                "no terminal states in this world; pass `--when <expr>` to mine low-PMI combinations at a convergence point"
                    .into()
            }
        });
    } else {
        // Compute exact first-hit policy mass per scope state in ONE forward pass.
        let abs_state_key: Vec<Option<usize>> = (0..n)
            .map(|sid| if scope_mask[sid] { Some(sid) } else { None })
            .collect();
        let (scope_state_mass, scope_total_mass, _) =
            forward_state_absorption(&dtmc, &abs_state_key, cfg.epsilon, cfg.max_iters);
        let z_scope = scope_total_mass.mid();

        // Candidate scalar non-`loc` variables active (`>= 2` distinct values) within `scope_states`.
        let mut active_scope_vars: Vec<u16> = Vec::new();
        for var in &prog.vars {
            if Some(var.id) == prog.loc_var_id {
                continue;
            }
            if let Some(ref fset) = filtered_var_ids
                && !fset.contains(&var.id)
            {
                continue;
            }
            if !matches!(
                var.ty,
                IrType::Bool | IrType::IntRange { .. } | IrType::Enum(_) | IrType::Region
            ) {
                continue;
            }
            let mut vals = BTreeSet::new();
            for &sid in &scope_states {
                vals.insert(graph.states[sid].vars[var.id as usize]);
            }
            if vals.len() >= 2 {
                active_scope_vars.push(var.id);
            }
        }

        // Precompute exact first-hit absorbing MDP for MDP-max verification of candidates.
        let abs_mdp = mdp.with_absorbing(&scope_mask);

        struct RawCandidate {
            var_a_id: u16,
            var_b_id: u16,
            val_a_raw: Value,
            val_b_raw: Value,
            val_a: String,
            val_b: String,
            joint_p: f64,
            marg_a: f64,
            marg_b: f64,
            pmi_bits: Option<f64>,
            reason: String,
            earliest_sid: usize,
        }
        let mut raw_candidates: Vec<RawCandidate> = Vec::new();

        for i in 0..active_scope_vars.len() {
            for j in (i + 1)..active_scope_vars.len() {
                let va = active_scope_vars[i];
                let vb = active_scope_vars[j];
                let mut pair_mass: BTreeMap<(Value, Value), (f64, usize)> = BTreeMap::new();
                let mut marg_a_map: BTreeMap<Value, f64> = BTreeMap::new();
                let mut marg_b_map: BTreeMap<Value, f64> = BTreeMap::new();

                for &sid in &scope_states {
                    let st = &graph.states[sid];
                    let val_a = st.vars[va as usize];
                    let val_b = st.vars[vb as usize];
                    let p_s = scope_state_mass
                        .get(&sid)
                        .map(|iv| iv.lo)
                        .unwrap_or(0.0);
                    let entry = pair_mass.entry((val_a, val_b)).or_insert((0.0, sid));
                    entry.0 += p_s;
                    *marg_a_map.entry(val_a).or_insert(0.0) += p_s;
                    *marg_b_map.entry(val_b).or_insert(0.0) += p_s;
                }

                let distinct_pairs = pair_mass.len();
                for ((val_a_raw, val_b_raw), (raw_joint, earliest_sid)) in pair_mass {
                    let joint_p = if z_scope > 0.0 {
                        (raw_joint / z_scope).clamp(0.0, 1.0)
                    } else {
                        0.0
                    };
                    let marg_a = if z_scope > 0.0 {
                        (marg_a_map.get(&val_a_raw).copied().unwrap_or(0.0) / z_scope)
                            .clamp(0.0, 1.0)
                    } else {
                        0.0
                    };
                    let marg_b = if z_scope > 0.0 {
                        (marg_b_map.get(&val_b_raw).copied().unwrap_or(0.0) / z_scope)
                            .clamp(0.0, 1.0)
                    } else {
                        0.0
                    };

                    let pmi_bits = if joint_p <= 0.0 {
                        None
                    } else if marg_a > 0.0 && marg_b > 0.0 {
                        Some((joint_p / (marg_a * marg_b)).log2())
                    } else {
                        None
                    };

                    let is_low_pmi = match pmi_bits {
                        None => true,
                        Some(v) => v <= cfg.pmi_threshold_bits,
                    };
                    let is_rare = distinct_pairs >= 2 && joint_p <= cfg.rare_mass_threshold;
                    if !is_low_pmi && !is_rare {
                        continue;
                    }
                    let reason = match (is_low_pmi, is_rare) {
                        (true, true) => "low-PMI & rare-but-reachable".into(),
                        (true, false) => "low-PMI anti-correlated".into(),
                        (false, true) => "rare-but-reachable".into(),
                        (false, false) => unreachable!(),
                    };

                    raw_candidates.push(RawCandidate {
                        var_a_id: va,
                        var_b_id: vb,
                        val_a_raw,
                        val_b_raw,
                        val_a: prog.format_value(&prog.vars[va as usize].ty, val_a_raw),
                        val_b: prog.format_value(&prog.vars[vb as usize].ty, val_b_raw),
                        joint_p,
                        marg_a,
                        marg_b,
                        pmi_bits,
                        reason,
                        earliest_sid,
                    });
                }
            }
        }

        // Rank most surprising first: `-inf` PMI first, then lowest PMI, then lowest joint prob,
        // then deterministic lexicographic tie-breaking.
        raw_candidates.sort_by(|a, b| {
            let pmi_a = a.pmi_bits.unwrap_or(f64::NEG_INFINITY);
            let pmi_b = b.pmi_bits.unwrap_or(f64::NEG_INFINITY);
            pmi_a
                .partial_cmp(&pmi_b)
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| {
                    a.joint_p
                        .partial_cmp(&b.joint_p)
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
                .then_with(|| prog.vars[a.var_a_id as usize].name.cmp(&prog.vars[b.var_a_id as usize].name))
                .then_with(|| prog.vars[a.var_b_id as usize].name.cmp(&prog.vars[b.var_b_id as usize].name))
                .then_with(|| a.val_a.cmp(&b.val_a))
                .then_with(|| a.val_b.cmp(&b.val_b))
        });

        for cand in raw_candidates.into_iter().take(cfg.top_k) {
            let mut tgt_mask = vec![false; n];
            for &sid in &scope_states {
                let st = &graph.states[sid];
                if st.vars[cand.var_a_id as usize] == cand.val_a_raw
                    && st.vars[cand.var_b_id as usize] == cand.val_b_raw
                {
                    tgt_mask[sid] = true;
                }
            }
            let mdp_max_prob = mdp.aggregate_init_max(&abs_mdp.reach_prob_max(
                &tgt_mask,
                cfg.epsilon,
                cfg.max_iters,
            )?);
            // Invariant B5: only surface genuinely reachable pairs (`P_mdp_max > 0`).
            if mdp_max_prob.hi <= 0.0 {
                continue;
            }
            let (witness_trace, trace_replayed) = verify_witness(prog, &graph, cand.earliest_sid);
            surprising_combinations.push(SurprisingCombo {
                var_a: prog.vars[cand.var_a_id as usize].name.clone(),
                val_a: cand.val_a,
                var_b: prog.vars[cand.var_b_id as usize].name.clone(),
                val_b: cand.val_b,
                joint_policy_prob: cand.joint_p,
                marginal_a_prob: cand.marg_a,
                marginal_b_prob: cand.marg_b,
                pmi_bits: cand.pmi_bits,
                mdp_max_prob,
                reason: cand.reason,
                witness_trace,
                trace_replayed,
            });
        }
    }

    // -----------------------------------------------------------------------
    // Part E: Companion Interjection Reachability & Dead-Hook Audit (Issue #25)
    // -----------------------------------------------------------------------
    let mut interjection_blindspots = Vec::with_capacity(prog.interjections.len());
    if !prog.interjections.is_empty() {
        let mut fired_states: Vec<Vec<bool>> = vec![vec![false; n]; prog.interjections.len()];
        let mut ambient_interj_nodes = std::collections::HashSet::new();
        for interj in &prog.interjections {
            if prog.nodes[interj.node_id as usize].ambient {
                ambient_interj_nodes.insert(interj.node_id);
            }
        }
        for (sid, st) in graph.states.iter().enumerate() {
            for (lbl, _) in &graph.edges[sid] {
                if matches!(
                    lbl,
                    TransitionLabel::EnterDialogue { .. } | TransitionLabel::ChooseDialogue { .. }
                ) {
                    for iid in jaquay_ir::interjections_fired_by_dialogue_step(prog, st, lbl) {
                        fired_states[iid as usize][sid] = true;
                    }
                }
            }
            for &nid in &ambient_interj_nodes {
                if ambient_node_matches_state(prog, nid, st) {
                    for iid in jaquay_ir::interjections_fired_by_ambient(prog, st, nid) {
                        fired_states[iid as usize][sid] = true;
                    }
                }
            }
        }
        for interj in &prog.interjections {
            let iid = interj.id as usize;
            let node = &prog.nodes[interj.node_id as usize];
            let actor = prog.actors[interj.actor_id as usize].name.clone();
            let guard = jaquay_ir::render_expr(prog, &interj.guard);
            let firing_states = fired_states[iid].iter().filter(|&&b| b).count();
            let dead = firing_states == 0;
            let hit_mass = if dead {
                ProbInterval::ZERO
            } else {
                mdp.aggregate_init_avg(&dtmc.reach_prob_max(
                    &fired_states[iid],
                    cfg.epsilon,
                    cfg.max_iters,
                )?)
            };
            interjection_blindspots.push(InterjectionBlindspot {
                interjection_id: interj.id,
                actor,
                node: node.title.clone(),
                ambient: node.ambient,
                slot: interj.slot.clone(),
                guard,
                dead,
                firing_states,
                hit_mass,
            });
        }
        interjection_blindspots.sort_by(|a, b| {
            b.dead
                .cmp(&a.dead)
                .then_with(|| {
                    a.hit_mass
                        .mid()
                        .partial_cmp(&b.hit_mass.mid())
                        .unwrap_or(std::cmp::Ordering::Equal)
                })
                .then_with(|| a.interjection_id.cmp(&b.interjection_id))
        });
    }

    let phase_audits = crate::phases::compute_phase_mutations_on_graph(prog, &graph);
    let (consequence_depth, emit_collapse) =
        crate::consequence::compute_consequence_and_emit_audits(prog, &graph);

    Ok(BlindspotReport {
        states_explored: n,
        truncated: false,
        policy: cfg.policy,
        epsilon: cfg.epsilon,
        scope_label: scope.map(|(s, _)| s.to_string()),
        region_blindspots,
        node_blindspots,
        wildcard_tables,
        surprising_combinations,
        surprising_scope_note,
        interjection_blindspots,
        phase_audits,
        consequence_depth,
        emit_collapse,
    })
}
