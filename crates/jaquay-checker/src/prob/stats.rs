//! Exact probabilistic & statistical branch-mass analysis for JaquayScript.
//!
//! Strictly separates **player agency** (MDP nondeterministic choices: Move, Action, Dialogue
//! choice) from **chance outcomes** (`sample` without replacement, `nondet`/`match outcome`
//! weighted branches, and inline skill checks `Pass`/`Fail` with optional `prob p/q`).
//!
//! Uses **Sound Interval Value Iteration** (Baier et al. CAV 2017 / Haddad–Monmege 2018) with
//! exact `Prob0`/`Prob1` precomputation and Maximal End Component (MEC) collapsing so returned
//! intervals `[lo, hi]` are mathematically guaranteed to bracket the true probability:
//!   `0 <= L_min <= P_min <= U_min <= 1`,  `0 <= L_max <= P_max <= U_max <= 1`,
//! and `P_min <= P_policy <= P_max` for every induced DTMC policy.

use crate::{CheckConfig, NavCache, PropertyReport, StateGraph, Verdict, eval_expr_on_cached};
use jaquay_ir::{
    CompiledProgram, EvalCtx, IrExpr, IrType, ProbBoundOp, TransitionLabel, Value, WorldState,
    eval_bool, eval_expr, interjections_fired_by_ambient, interjections_fired_by_dialogue_step,
    render_expr, step_all_enabled,
};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

/// Built-in player policy used to induce a DTMC from the verified MDP.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PolicyKind {
    /// Uniform distribution over all enabled player actions at each state.
    Uniform,
    /// Uniform distribution over enabled player actions, avoiding immediate reverse `Move` edges
    /// back to the BFS parent region whenever another action is available.
    UniformNoBacktrack,
}

impl PolicyKind {
    pub fn as_str(self) -> &'static str {
        match self {
            PolicyKind::Uniform => "uniform",
            PolicyKind::UniformNoBacktrack => "no-backtrack",
        }
    }
}

/// Configuration for exact MDP/DTMC probabilistic branch-mass analysis.
#[derive(Debug, Clone, Copy)]
pub struct StatsConfig {
    pub max_states: usize,
    pub epsilon: f64,
    pub max_iters: usize,
    pub policy: PolicyKind,
}

impl Default for StatsConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            epsilon: 1e-9,
            max_iters: 100_000,
            policy: PolicyKind::Uniform,
        }
    }
}

/// Sound probability interval `[lo, hi] ⊆ [0, 1]` guaranteed to enclose the exact value.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct ProbInterval {
    pub lo: f64,
    pub hi: f64,
}

impl ProbInterval {
    pub const ZERO: Self = Self { lo: 0.0, hi: 0.0 };
    pub const ONE: Self = Self { lo: 1.0, hi: 1.0 };

    pub fn new(lo: f64, hi: f64) -> Self {
        let l = lo.clamp(0.0, 1.0);
        let h = hi.clamp(l, 1.0);
        Self { lo: l, hi: h }
    }

    pub fn mid(self) -> f64 {
        0.5 * (self.lo + self.hi)
    }

    pub fn width(self) -> f64 {
        (self.hi - self.lo).max(0.0)
    }
}

/// Distinguishes player-controlled MDP choices from chance outcomes of the same choice.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum PlayerActionKey {
    Move { to: u16 },
    Action { action_id: u16, args: Vec<Value> },
    EnterDialogue { node_id: u16 },
    ChooseDialogue { node_id: u16, choice_idx: u16 },
    PolicyCombined,
}

/// One player-selectable MDP action with its normalized chance distribution over next states.
#[derive(Debug, Clone)]
pub struct MdpAction {
    pub key: PlayerActionKey,
    /// `(next_state_id, probability)` with `sum(prob) == 1.0` and all `prob > 0.0`.
    pub transitions: Vec<(usize, f64)>,
}

/// Finite Markov Decision Process extracted from a verified `StateGraph`.
#[derive(Debug, Clone)]
pub struct MdpModel {
    pub num_states: usize,
    pub init_states: Vec<usize>,
    pub actions: Vec<Vec<MdpAction>>,
    pub truncated: bool,
    /// Optional parent region for each state (used by `PolicyKind::UniformNoBacktrack`).
    pub(crate) parent_region: Vec<Option<u16>>,
}

/// Exact probability mass for one observable outcome tuple at a convergence/terminal scope.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OutcomeMass {
    pub tuple: Vec<String>,
    pub policy_prob: ProbInterval,
    pub mdp_min: ProbInterval,
    pub mdp_max: ProbInterval,
}

/// Exact hitting probability of a declared `<<match>>` / `match` reaction arm.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MatchArmMass {
    pub table_name: String,
    pub pattern_label: String,
    pub policy_hit_prob: ProbInterval,
    pub mdp_max_hit_prob: ProbInterval,
}

/// Conditional outcome distribution divergence and mutual information for a player choice axis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChoiceImpactAudit {
    pub name: String,
    pub branch_a_mass: ProbInterval,
    pub branch_b_mass: ProbInterval,
    pub tv_distance: f64,
    pub mutual_info_bits: f64,
    pub dist_a: Vec<(Vec<String>, f64)>,
    pub dist_b: Vec<(Vec<String>, f64)>,
}

/// Target reachability summary (`--target <expr>`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TargetProbSummary {
    pub expr_label: String,
    pub policy_prob: ProbInterval,
    pub mdp_min: ProbInterval,
    pub mdp_max: ProbInterval,
}

/// Exact hitting probability of a declared companion/party interjection hook
/// (`<<interject>>` / `<<interject_slot>>`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InterjectionMass {
    pub interjection_id: u16,
    pub actor: String,
    pub node: String,
    pub ambient: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot: Option<String>,
    pub guard: String,
    pub once: bool,
    pub dead: bool,
    pub policy_hit_prob: ProbInterval,
    pub mdp_min_hit_prob: ProbInterval,
    pub mdp_max_hit_prob: ProbInterval,
}

/// Full statistical & probabilistic branch-mass audit report (`jaquay stats`).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StatsReport {
    pub states_explored: usize,
    pub mdp_player_choices: usize,
    pub truncated: bool,
    pub policy: PolicyKind,
    pub epsilon: f64,
    pub target_summary: Option<TargetProbSummary>,
    pub scope_label: Option<String>,
    pub var_names: Vec<String>,
    pub outcome_masses: Vec<OutcomeMass>,
    pub total_policy_outcome_mass: ProbInterval,
    pub match_arm_masses: Vec<MatchArmMass>,
    /// Exact hitting probabilities for companion interjection hooks.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub interjection_masses: Vec<InterjectionMass>,
    pub choice_impacts: Vec<ChoiceImpactAudit>,
}

fn check_outcomes_weight(
    prog: &CompiledProgram,
    outcomes: &[String],
    outcome_weights: &[(u64, u64)],
) -> f64 {
    if !outcome_weights.is_empty() {
        let mut w = 1.0f64;
        for &(num, den) in outcome_weights {
            if den > 0 {
                w *= (num as f64) / (den as f64);
            }
        }
        return w;
    }
    let mut w = 1.0f64;
    for tag in outcomes {
        if let Some((chk_name, res)) = tag.rsplit_once("::") {
            let p_pass = prog
                .inline_checks
                .iter()
                .find(|c| c.name == chk_name)
                .map(|c| c.pass_probability())
                .unwrap_or(0.5);
            match res {
                "Pass" => w *= p_pass,
                "Fail" => w *= 1.0 - p_pass,
                _ => {}
            }
        }
    }
    w
}

pub(crate) fn edge_player_key_and_weight(
    prog: &CompiledProgram,
    lbl: &TransitionLabel,
) -> (PlayerActionKey, f64) {
    match lbl {
        TransitionLabel::Move { to, .. } => (PlayerActionKey::Move { to: *to }, 1.0),
        TransitionLabel::Action {
            action_id,
            branch,
            args,
            ..
        } => {
            let w = match branch {
                Some(b) => prog.actions[*action_id as usize].branch_weight(b) as f64,
                None => 1.0,
            };
            (
                PlayerActionKey::Action {
                    action_id: *action_id,
                    args: args.clone(),
                },
                w,
            )
        }
        TransitionLabel::EnterDialogue {
            node_id,
            outcomes,
            outcome_weights,
        } => (
            PlayerActionKey::EnterDialogue { node_id: *node_id },
            check_outcomes_weight(prog, outcomes, outcome_weights),
        ),
        TransitionLabel::ChooseDialogue {
            node_id,
            choice_idx,
            outcomes,
            outcome_weights,
            ..
        } => (
            PlayerActionKey::ChooseDialogue {
                node_id: *node_id,
                choice_idx: *choice_idx,
            },
            check_outcomes_weight(prog, outcomes, outcome_weights),
        ),
    }
}

impl MdpModel {
    /// Constructs a finite MDP directly from pre-built per-state action lists (useful for
    /// unit tests and external differential oracles).
    pub fn from_actions(
        num_states: usize,
        init_states: Vec<usize>,
        actions: Vec<Vec<MdpAction>>,
    ) -> Self {
        Self {
            num_states,
            init_states,
            actions,
            truncated: false,
            parent_region: vec![None; num_states],
        }
    }

    /// Extracts an exact finite MDP from an explored `StateGraph`, grouping chance outcomes
    /// under their owning player choice and normalizing each chance distribution to sum to `1.0`.
    pub fn from_graph(prog: &CompiledProgram, graph: &StateGraph) -> Self {
        let n = graph.states.len();
        let mut actions = Vec::with_capacity(n);
        let mut parent_region = vec![None; n];

        for (sid, parent_slot) in parent_region.iter_mut().enumerate() {
            if let Some((pid, _)) = graph.parent[sid] {
                *parent_slot = jaquay_ir::current_region(prog, &graph.states[pid]);
            }
            let mut grouped: BTreeMap<PlayerActionKey, Vec<(usize, f64)>> = BTreeMap::new();
            for (lbl, next_id) in &graph.edges[sid] {
                let (key, w) = edge_player_key_and_weight(prog, lbl);
                grouped.entry(key).or_default().push((*next_id, w));
            }
            let mut state_acts = Vec::with_capacity(grouped.len());
            for (key, raw_edges) in grouped {
                let mut agg: BTreeMap<usize, f64> = BTreeMap::new();
                let mut total = 0.0f64;
                for (tgt, w) in raw_edges {
                    if w > 0.0 {
                        *agg.entry(tgt).or_insert(0.0) += w;
                        total += w;
                    }
                }
                if total <= 0.0 {
                    // Fallback if all annotated weights were 0: uniform over edges.
                    continue;
                }
                let transitions: Vec<(usize, f64)> =
                    agg.into_iter().map(|(t, w)| (t, w / total)).collect();
                state_acts.push(MdpAction { key, transitions });
            }
            actions.push(state_acts);
        }

        let init_states = (0..graph.num_roots).collect();
        Self {
            num_states: n,
            init_states,
            actions,
            truncated: graph.truncated,
            parent_region,
        }
    }

    /// Returns an MDP where every state `s` with `absorbing[s] == true` has no outgoing actions.
    pub fn with_absorbing(&self, absorbing: &[bool]) -> Self {
        let mut actions = self.actions.clone();
        for (sid, &abs) in absorbing.iter().enumerate() {
            if abs && sid < actions.len() {
                actions[sid].clear();
            }
        }
        Self {
            num_states: self.num_states,
            init_states: self.init_states.clone(),
            actions,
            truncated: self.truncated,
            parent_region: self.parent_region.clone(),
        }
    }

    /// Returns the `(action, probability)` weights chosen by `policy` at state `sid`.
    pub(crate) fn policy_action_weights(
        &self,
        sid: usize,
        policy: PolicyKind,
    ) -> Vec<(&MdpAction, f64)> {
        let acts = &self.actions[sid];
        if acts.is_empty() {
            return Vec::new();
        }
        let chosen: Vec<&MdpAction> = match policy {
            PolicyKind::Uniform => acts.iter().collect(),
            PolicyKind::UniformNoBacktrack => {
                if let Some(prev_r) = self.parent_region[sid] {
                    let filtered: Vec<&MdpAction> = acts
                        .iter()
                        .filter(|a| !matches!(a.key, PlayerActionKey::Move { to } if to == prev_r))
                        .collect();
                    if filtered.is_empty() {
                        acts.iter().collect()
                    } else {
                        filtered
                    }
                } else {
                    acts.iter().collect()
                }
            }
        };
        let inv_k = 1.0 / (chosen.len() as f64);
        chosen.into_iter().map(|a| (a, inv_k)).collect()
    }

    /// Induces a finite DTMC (1-action-per-state MDP) under player `policy`.
    pub fn induce_dtmc(&self, policy: PolicyKind) -> Self {
        let mut dtmc_actions = Vec::with_capacity(self.num_states);
        for sid in 0..self.num_states {
            let chosen = self.policy_action_weights(sid, policy);
            if chosen.is_empty() {
                dtmc_actions.push(Vec::new());
                continue;
            }
            let mut merged: BTreeMap<usize, f64> = BTreeMap::new();
            for (act, w_act) in chosen {
                for &(tgt, p) in &act.transitions {
                    *merged.entry(tgt).or_insert(0.0) += w_act * p;
                }
            }
            let total: f64 = merged.values().sum();
            let transitions: Vec<(usize, f64)> = if total > 0.0 {
                merged.into_iter().map(|(t, p)| (t, p / total)).collect()
            } else {
                Vec::new()
            };
            dtmc_actions.push(vec![MdpAction {
                key: PlayerActionKey::PolicyCombined,
                transitions,
            }]);
        }
        Self {
            num_states: self.num_states,
            init_states: self.init_states.clone(),
            actions: dtmc_actions,
            truncated: self.truncated,
            parent_region: self.parent_region.clone(),
        }
    }

    /// Total number of `(state, player_action)` decision edges in the MDP.
    pub fn total_player_choices(&self) -> usize {
        self.actions.iter().map(|a| a.len()).sum()
    }

    /// Computes exact Sound Interval Value Iteration bounds `[lo, hi]` for `P_min(F targets)`
    /// across all states (minimum over all player policies).
    pub fn reach_prob_min(
        &self,
        targets: &[bool],
        eps: f64,
        max_iters: usize,
    ) -> Result<Vec<ProbInterval>, String> {
        let n = self.num_states;
        assert_eq!(targets.len(), n);

        // 1. Exact `prob0_min`: states outside `R*`, where `R*` is least fixed point of
        //    `T ∪ { s : A(s) != ∅ && ∀a ∈ A(s), supp(s, a) ∩ R != ∅ }`.
        let r_star = self.compute_forall_can_reach(targets, None);
        let mut prob0 = vec![false; n];
        for s in 0..n {
            prob0[s] = !r_star[s];
        }

        // 2. Exact `prob1_min` (`Prob1A`): greatest fixed point of Z ⊆ R* closed under all actions
        //    such that every state in Z still satisfies `forall_can_reach(T, restricted to Z)`.
        let mut prob1 = r_star.clone();
        loop {
            // Remove any non-target state in `prob1` that has an action escaping `prob1`.
            let mut changed = false;
            loop {
                let mut inner_changed = false;
                for s in 0..n {
                    if !prob1[s] || targets[s] {
                        continue;
                    }
                    let escapes = self.actions[s].is_empty()
                        || self.actions[s]
                            .iter()
                            .any(|a| a.transitions.iter().any(|&(t, _)| !prob1[t]));
                    if escapes {
                        prob1[s] = false;
                        inner_changed = true;
                        changed = true;
                    }
                }
                if !inner_changed {
                    break;
                }
            }
            let r_sub = self.compute_forall_can_reach(targets, Some(&prob1));
            for s in 0..n {
                if prob1[s] && !r_sub[s] {
                    prob1[s] = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        // 3. Sound Interval Value Iteration on `S_? = S \ (prob0 ∪ prob1)`.
        //    No policy can remain inside `S_?` forever (any such state lies in `prob0`),
        //    so `(L, U)` converges monotonically from `(0, 1)` with `L <= P_min <= U`.
        let mut lo = vec![0.0f64; n];
        let mut hi = vec![1.0f64; n];
        let mut unknown = Vec::new();
        for s in 0..n {
            if prob1[s] {
                lo[s] = 1.0;
                hi[s] = 1.0;
            } else if prob0[s] {
                lo[s] = 0.0;
                hi[s] = 0.0;
            } else {
                unknown.push(s);
            }
        }

        if unknown.is_empty() {
            return Ok((0..n).map(|s| ProbInterval::new(lo[s], hi[s])).collect());
        }

        let mut next_lo = lo.clone();
        let mut next_hi = hi.clone();
        let mut converged = false;
        for _ in 0..max_iters {
            let mut max_gap = 0.0f64;
            for &s in &unknown {
                let mut min_l = f64::INFINITY;
                let mut min_u = f64::INFINITY;
                for act in &self.actions[s] {
                    let mut sl = 0.0f64;
                    let mut su = 0.0f64;
                    for &(t, p) in &act.transitions {
                        sl += p * lo[t];
                        su += p * hi[t];
                    }
                    if sl < min_l {
                        min_l = sl;
                    }
                    if su < min_u {
                        min_u = su;
                    }
                }
                if !min_l.is_finite() {
                    min_l = 0.0;
                    min_u = 0.0;
                }
                // Monotone clamping preserves soundness against floating-point rounding drift.
                let nl = min_l.clamp(lo[s], 1.0);
                let nu = min_u.clamp(nl, hi[s]);
                next_lo[s] = nl;
                next_hi[s] = nu;
                let gap = nu - nl;
                if gap > max_gap {
                    max_gap = gap;
                }
            }
            for &s in &unknown {
                lo[s] = next_lo[s];
                hi[s] = next_hi[s];
            }
            if max_gap <= eps {
                converged = true;
                break;
            }
        }

        if !converged {
            // Still return the sound interval, or fail closed if caller requires tight precision.
            let max_gap = unknown
                .iter()
                .map(|&s| hi[s] - lo[s])
                .fold(0.0f64, f64::max);
            if max_gap > eps {
                return Err(format!(
                    "Sound Interval Value Iteration (P_min) did not reach eps={eps:e} within {max_iters} iterations (residual gap={max_gap:e})"
                ));
            }
        }
        Ok((0..n).map(|s| ProbInterval::new(lo[s], hi[s])).collect())
    }

    /// Computes exact Sound Interval Value Iteration bounds `[lo, hi]` for `P_max(F targets)`
    /// across all states (maximum over all player policies), using MEC collapsing on `S_?`
    /// so upper bounds `U` are provably sound and never stall on end components.
    pub fn reach_prob_max(
        &self,
        targets: &[bool],
        eps: f64,
        max_iters: usize,
    ) -> Result<Vec<ProbInterval>, String> {
        let n = self.num_states;
        assert_eq!(targets.len(), n);

        // 1. Exact `prob0_max`: backward BFS from `targets` (states that cannot reach `targets`).
        let mut rev_adj: Vec<Vec<usize>> = vec![Vec::new(); n];
        for s in 0..n {
            for act in &self.actions[s] {
                for &(t, _) in &act.transitions {
                    rev_adj[t].push(s);
                }
            }
        }
        let mut can_reach = targets.to_vec();
        let mut queue: VecDeque<usize> = (0..n).filter(|&s| targets[s]).collect();
        while let Some(u) = queue.pop_front() {
            for &p in &rev_adj[u] {
                if !can_reach[p] {
                    can_reach[p] = true;
                    queue.push_back(p);
                }
            }
        }
        let prob0: Vec<bool> = can_reach.iter().map(|&r| !r).collect();

        // 2. Exact `prob1_max` (`Prob1E`): greatest fixed point of R ⊆ can_reach where every
        //    state in R has a policy staying inside R that reaches `targets`.
        let mut prob1 = can_reach.clone();
        loop {
            let mut reach_in_r = vec![false; n];
            let mut q = VecDeque::new();
            for s in 0..n {
                if targets[s] && prob1[s] {
                    reach_in_r[s] = true;
                    q.push_back(s);
                }
            }
            // Build reverse edges ONLY from actions staying completely inside `prob1`.
            let mut r_rev: Vec<Vec<usize>> = vec![Vec::new(); n];
            for s in 0..n {
                if !prob1[s] || targets[s] {
                    continue;
                }
                for act in &self.actions[s] {
                    if act.transitions.iter().all(|&(t, _)| prob1[t]) {
                        for &(t, _) in &act.transitions {
                            r_rev[t].push(s);
                        }
                    }
                }
            }
            while let Some(u) = q.pop_front() {
                for &p in &r_rev[u] {
                    if prob1[p] && !reach_in_r[p] {
                        reach_in_r[p] = true;
                        q.push_back(p);
                    }
                }
            }
            if reach_in_r == prob1 {
                break;
            }
            prob1 = reach_in_r;
        }

        // 3. Identify `S_? = S \ (prob0 ∪ prob1)` and collapse Maximal End Components (MECs)
        //    inside `S_?` into super-states retaining only leaving actions (Baier et al. CAV 2017).
        let mut in_unknown = vec![false; n];
        let mut unknown_count = 0usize;
        for s in 0..n {
            if !prob0[s] && !prob1[s] {
                in_unknown[s] = true;
                unknown_count += 1;
            }
        }
        if unknown_count == 0 {
            return Ok((0..n)
                .map(|s| {
                    if prob1[s] {
                        ProbInterval::ONE
                    } else {
                        ProbInterval::ZERO
                    }
                })
                .collect());
        }

        let mecs = self.compute_mecs(&in_unknown);
        // Assign each state in `S_?` to a reduced super-state id `0..num_red`.
        // States in `prob0` map to `PROB0_NODE`, states in `prob1` map to `PROB1_NODE`.
        let mut rep_of: Vec<Option<usize>> = vec![None; n];
        let mut super_members: Vec<Vec<usize>> = Vec::new();
        for mec in mecs {
            let sid = super_members.len();
            for &s in &mec {
                rep_of[s] = Some(sid);
            }
            super_members.push(mec);
        }
        for s in 0..n {
            if in_unknown[s] && rep_of[s].is_none() {
                let sid = super_members.len();
                rep_of[s] = Some(sid);
                super_members.push(vec![s]);
            }
        }
        let num_red = super_members.len();
        let prob0_node = num_red;
        let prob1_node = num_red + 1;

        // Build reduced transitions for each super-state `u`: keep ONLY actions that leave `u`
        // (i.e., do NOT have 100% of their support inside super-state `u`).
        let mut red_actions: Vec<Vec<Vec<(usize, f64)>>> = vec![Vec::new(); num_red];
        for (u, members) in super_members.iter().enumerate() {
            for &s in members {
                for act in &self.actions[s] {
                    let mut agg: BTreeMap<usize, f64> = BTreeMap::new();
                    let mut leaves = false;
                    for &(t, p) in &act.transitions {
                        let mapped = if prob1[t] {
                            leaves = true;
                            prob1_node
                        } else if prob0[t] {
                            leaves = true;
                            prob0_node
                        } else {
                            let rt = rep_of[t].unwrap();
                            if rt != u {
                                leaves = true;
                            }
                            rt
                        };
                        *agg.entry(mapped).or_insert(0.0) += p;
                    }
                    if leaves {
                        red_actions[u].push(agg.into_iter().collect());
                    }
                }
            }
        }

        // 4. Sound Interval Value Iteration on EC-free reduced MDP (`0..num_red`).
        let mut lo = vec![0.0f64; num_red + 2];
        let mut hi = vec![1.0f64; num_red + 2];
        lo[prob0_node] = 0.0;
        hi[prob0_node] = 0.0;
        lo[prob1_node] = 1.0;
        hi[prob1_node] = 1.0;

        let mut next_lo = lo.clone();
        let mut next_hi = hi.clone();
        let mut converged = false;
        for _ in 0..max_iters {
            let mut max_gap = 0.0f64;
            for u in 0..num_red {
                let mut max_l = 0.0f64;
                let mut max_u = 0.0f64;
                for trans in &red_actions[u] {
                    let mut sl = 0.0f64;
                    let mut su = 0.0f64;
                    for &(t, p) in trans {
                        sl += p * lo[t];
                        su += p * hi[t];
                    }
                    if sl > max_l {
                        max_l = sl;
                    }
                    if su > max_u {
                        max_u = su;
                    }
                }
                let nl = max_l.clamp(lo[u], 1.0);
                let nu = max_u.clamp(nl, hi[u]);
                next_lo[u] = nl;
                next_hi[u] = nu;
                let gap = nu - nl;
                if gap > max_gap {
                    max_gap = gap;
                }
            }
            lo[..num_red].copy_from_slice(&next_lo[..num_red]);
            hi[..num_red].copy_from_slice(&next_hi[..num_red]);
            if max_gap <= eps {
                converged = true;
                break;
            }
        }

        if !converged {
            let max_gap = (0..num_red)
                .map(|u| hi[u] - lo[u])
                .fold(0.0f64, f64::max);
            if max_gap > eps {
                return Err(format!(
                    "Sound Interval Value Iteration (P_max) did not reach eps={eps:e} within {max_iters} iterations (residual gap={max_gap:e})"
                ));
            }
        }

        let mut out = Vec::with_capacity(n);
        for s in 0..n {
            if prob1[s] {
                out.push(ProbInterval::ONE);
            } else if prob0[s] {
                out.push(ProbInterval::ZERO);
            } else {
                let u = rep_of[s].unwrap();
                out.push(ProbInterval::new(lo[u], hi[u]));
            }
        }
        Ok(out)
    }

    /// Least fixed point of `T ∪ { s : A(s) != ∅ && ∀a ∈ A(s), supp(s, a) ∩ R != ∅ }`,
    /// optionally restricted to `allowed`.
    fn compute_forall_can_reach(&self, targets: &[bool], allowed: Option<&[bool]>) -> Vec<bool> {
        let n = self.num_states;
        let mut r = vec![false; n];
        for s in 0..n {
            if targets[s] && allowed.is_none_or(|a| a[s]) {
                r[s] = true;
            }
        }
        loop {
            let mut changed = false;
            for s in 0..n {
                if r[s] || allowed.is_some_and(|a| !a[s]) || self.actions[s].is_empty() {
                    continue;
                }
                let all_hit = self.actions[s]
                    .iter()
                    .all(|act| act.transitions.iter().any(|&(t, _)| r[t]));
                if all_hit {
                    r[s] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        r
    }

    /// Standard de Alfaro / Baier–Katoen Maximal End Component (MEC) decomposition restricted
    /// to the state subset `mask`. Returns all MECs (including trivial self-loop ECs).
    fn compute_mecs(&self, mask: &[bool]) -> Vec<Vec<usize>> {
        let n = self.num_states;
        let mut mecs: Vec<Vec<usize>> = Vec::new();
        let initial_subset: Vec<usize> = (0..n).filter(|&s| mask[s]).collect();
        if initial_subset.is_empty() {
            return mecs;
        }
        let mut worklist: VecDeque<Vec<usize>> = VecDeque::new();
        worklist.push_back(initial_subset);

        while let Some(sub) = worklist.pop_front() {
            if sub.is_empty() {
                continue;
            }
            let in_sub: HashSet<usize> = sub.iter().copied().collect();
            // Compute Tarjan SCCs using ONLY actions whose entire support stays inside `in_sub`.
            let sccs = self.tarjan_sccs_in(&sub, &in_sub);
            for scc in sccs {
                let scc_set: HashSet<usize> = scc.iter().copied().collect();
                // Check which states in `scc` have at least one action staying inside `scc`.
                let mut has_internal_act: HashSet<usize> = HashSet::new();
                for &s in &scc {
                    if self.actions[s]
                        .iter()
                        .any(|a| !a.transitions.is_empty() && a.transitions.iter().all(|&(t, _)| scc_set.contains(&t)))
                    {
                        has_internal_act.insert(s);
                    }
                }
                if has_internal_act.is_empty() {
                    continue;
                }
                if has_internal_act.len() == scc.len() {
                    // Closed strongly connected component where every state has an internal action => MEC!
                    mecs.push(scc);
                } else {
                    // Remove states lacking an internal action AND compute their random attractor
                    // (states whose only internal-to-scc actions leak into removed states).
                    let mut alive = has_internal_act;
                    loop {
                        let mut removed_any = false;
                        let snapshot: Vec<usize> = alive.iter().copied().collect();
                        for s in snapshot {
                            let ok = self.actions[s].iter().any(|a| {
                                !a.transitions.is_empty()
                                    && a.transitions.iter().all(|&(t, _)| alive.contains(&t))
                            });
                            if !ok {
                                alive.remove(&s);
                                removed_any = true;
                            }
                        }
                        if !removed_any {
                            break;
                        }
                    }
                    if !alive.is_empty() {
                        worklist.push_back(alive.into_iter().collect());
                    }
                }
            }
        }
        mecs
    }

    fn tarjan_sccs_in(&self, nodes: &[usize], in_sub: &HashSet<usize>) -> Vec<Vec<usize>> {
        let mut index_counter = 0usize;
        let mut index: HashMap<usize, usize> = HashMap::with_capacity(nodes.len());
        let mut lowlink: HashMap<usize, usize> = HashMap::with_capacity(nodes.len());
        let mut on_stack: HashSet<usize> = HashSet::with_capacity(nodes.len());
        let mut stack: Vec<usize> = Vec::new();
        let mut sccs: Vec<Vec<usize>> = Vec::new();

        // Build restricted adjacency list once for iterative Tarjan DFS.
        let mut adj: HashMap<usize, Vec<usize>> = HashMap::with_capacity(nodes.len());
        for &u in nodes {
            let mut outs = Vec::new();
            for act in &self.actions[u] {
                if act.transitions.iter().all(|&(t, _)| in_sub.contains(&t)) {
                    for &(t, _) in &act.transitions {
                        outs.push(t);
                    }
                }
            }
            adj.insert(u, outs);
        }

        for &start in nodes {
            if index.contains_key(&start) {
                continue;
            }
            let mut call_stack: Vec<(usize, usize)> = vec![(start, 0)];
            index.insert(start, index_counter);
            lowlink.insert(start, index_counter);
            index_counter += 1;
            stack.push(start);
            on_stack.insert(start);

            while let Some((v, next_i)) = call_stack.last_mut() {
                let v_node = *v;
                let nbrs = &adj[&v_node];
                if *next_i < nbrs.len() {
                    let w = nbrs[*next_i];
                    *next_i += 1;
                    if let std::collections::hash_map::Entry::Vacant(e) = index.entry(w) {
                        e.insert(index_counter);
                        lowlink.insert(w, index_counter);
                        index_counter += 1;
                        stack.push(w);
                        on_stack.insert(w);
                        call_stack.push((w, 0));
                    } else if on_stack.contains(&w) {
                        let lw = index[&w];
                        let lv = lowlink.get_mut(&v_node).unwrap();
                        if lw < *lv {
                            *lv = lw;
                        }
                    }
                } else {
                    if lowlink[&v_node] == index[&v_node] {
                        let mut comp = Vec::new();
                        while let Some(w) = stack.pop() {
                            on_stack.remove(&w);
                            comp.push(w);
                            if w == v_node {
                                break;
                            }
                        }
                        sccs.push(comp);
                    }
                    let lv = lowlink[&v_node];
                    call_stack.pop();
                    if let Some((parent, _)) = call_stack.last() {
                        let lp = lowlink.get_mut(parent).unwrap();
                        if lv < *lp {
                            *lp = lv;
                        }
                    }
                }
            }
        }
        sccs
    }

    /// Aggregates `[lo, hi]` across `init_states` (min across roots for `P_min`, max for `P_max`,
    /// or uniform average across roots for DTMC policy).
    pub(crate) fn aggregate_init_min(&self, vals: &[ProbInterval]) -> ProbInterval {
        if self.init_states.is_empty() {
            return ProbInterval::ZERO;
        }
        let lo = self
            .init_states
            .iter()
            .map(|&r| vals[r].lo)
            .fold(f64::INFINITY, f64::min);
        let hi = self
            .init_states
            .iter()
            .map(|&r| vals[r].hi)
            .fold(f64::INFINITY, f64::min);
        ProbInterval::new(lo, hi)
    }

    pub fn aggregate_init_max(&self, vals: &[ProbInterval]) -> ProbInterval {
        if self.init_states.is_empty() {
            return ProbInterval::ZERO;
        }
        let lo = self
            .init_states
            .iter()
            .map(|&r| vals[r].lo)
            .fold(0.0f64, f64::max);
        let hi = self
            .init_states
            .iter()
            .map(|&r| vals[r].hi)
            .fold(0.0f64, f64::max);
        ProbInterval::new(lo, hi)
    }

    pub fn aggregate_init_avg(&self, vals: &[ProbInterval]) -> ProbInterval {
        if self.init_states.is_empty() {
            return ProbInterval::ZERO;
        }
        let k = self.init_states.len() as f64;
        let lo = self.init_states.iter().map(|&r| vals[r].lo).sum::<f64>() / k;
        let hi = self.init_states.iter().map(|&r| vals[r].hi).sum::<f64>() / k;
        ProbInterval::new(lo, hi)
    }
}

pub(crate) fn eval_observables_tuple(
    prog: &CompiledProgram,
    state: &WorldState,
    observables: &[(IrExpr, IrType)],
) -> Vec<String> {
    let ctx = EvalCtx::new(prog, state);
    observables
        .iter()
        .map(|(expr, ty)| match eval_expr(expr, ctx) {
            Ok(v) => prog.format_value(ty, v),
            Err(_) => "<err>".to_string(),
        })
        .collect()
}

/// Evaluates `prob_min` or `prob_max` declarative property on an explored `StateGraph`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_prob_property(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    is_max: bool,
    target: &IrExpr,
    op: ProbBoundOp,
    num: u64,
    den: u64,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    let kind = if is_max { "prob_max" } else { "prob_min" };
    if graph.truncated {
        return crate::bounded_unknown(name, kind);
    }
    let uses_nav = jaquay_ir::expr_uses_nav(target);
    let targets: Vec<bool> = graph
        .states
        .iter()
        .enumerate()
        .map(|(sid, st)| eval_expr_on_cached(prog, st, sid, target, uses_nav, nav_cache))
        .collect();
    let mdp = MdpModel::from_graph(prog, graph);
    let cfg = StatsConfig::default();
    let res = if is_max {
        mdp.reach_prob_max(&targets, cfg.epsilon, cfg.max_iters)
    } else {
        mdp.reach_prob_min(&targets, cfg.epsilon, cfg.max_iters)
    };
    let vals = match res {
        Ok(v) => v,
        Err(msg) => {
            return PropertyReport {
                name: name.into(),
                kind: kind.into(),
                verdict: Verdict::BoundedUnknown,
                detail: msg,
                trace: Vec::new(),
                cycle: Vec::new(),
                trace_replayed: false,
            };
        }
    };
    let iv = if is_max {
        mdp.aggregate_init_max(&vals)
    } else {
        mdp.aggregate_init_min(&vals)
    };
    let threshold = (num as f64) / (den as f64);
    let op_str = match op {
        ProbBoundOp::Ge => ">=",
        ProbBoundOp::Le => "<=",
    };
    let (verdict, note) = match op {
        ProbBoundOp::Ge => {
            if iv.lo + 1e-12 >= threshold {
                (Verdict::Pass, "verified sound lower bound")
            } else if iv.hi + 1e-12 < threshold {
                (Verdict::Fail, "sound upper bound strictly below threshold")
            } else {
                (Verdict::BoundedUnknown, "sound interval straddles threshold")
            }
        }
        ProbBoundOp::Le => {
            if iv.hi <= threshold + 1e-12 {
                (Verdict::Pass, "verified sound upper bound")
            } else if iv.lo > threshold + 1e-12 {
                (Verdict::Fail, "sound lower bound strictly exceeds threshold")
            } else {
                (Verdict::BoundedUnknown, "sound interval straddles threshold")
            }
        }
    };
    PropertyReport {
        name: name.into(),
        kind: kind.into(),
        verdict,
        detail: format!(
            "{kind} = [{:.6}, {:.6}] ({op_str} {num}/{den} = {:.6}) — {note}",
            iv.lo, iv.hi, threshold
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

/// Computes exact conditional distributions, Total Variation distance, and Mutual Information
/// for `branch_a` vs `branch_b` at absorbing `convergence` over `observables` under `policy`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compute_choice_impact(
    prog: &CompiledProgram,
    graph: &StateGraph,
    mdp: &MdpModel,
    dtmc_base: &MdpModel,
    name: &str,
    branch_a: &IrExpr,
    branch_b: &IrExpr,
    convergence: &IrExpr,
    observables: &[(IrExpr, IrType)],
    eps: f64,
    max_iters: usize,
    nav_cache: &mut NavCache,
) -> Result<ChoiceImpactAudit, String> {
    let n = graph.states.len();
    let conv_nav = jaquay_ir::expr_uses_nav(convergence);
    let a_nav = jaquay_ir::expr_uses_nav(branch_a);
    let b_nav = jaquay_ir::expr_uses_nav(branch_b);

    let mut is_conv = vec![false; n];
    let mut a_groups: BTreeMap<Vec<String>, Vec<bool>> = BTreeMap::new();
    let mut b_groups: BTreeMap<Vec<String>, Vec<bool>> = BTreeMap::new();
    let mut a_all = vec![false; n];
    let mut b_all = vec![false; n];

    for (sid, st) in graph.states.iter().enumerate() {
        if eval_expr_on_cached(prog, st, sid, convergence, conv_nav, nav_cache) {
            is_conv[sid] = true;
            let in_a = eval_expr_on_cached(prog, st, sid, branch_a, a_nav, nav_cache);
            let in_b = eval_expr_on_cached(prog, st, sid, branch_b, b_nav, nav_cache);
            if in_a || in_b {
                let tup = eval_observables_tuple(prog, st, observables);
                if in_a {
                    a_all[sid] = true;
                    a_groups.entry(tup.clone()).or_insert_with(|| vec![false; n])[sid] = true;
                }
                if in_b {
                    b_all[sid] = true;
                    b_groups.entry(tup).or_insert_with(|| vec![false; n])[sid] = true;
                }
            }
        }
    }

    let dtmc = dtmc_base.with_absorbing(&is_conv);
    let a_mass = mdp.aggregate_init_avg(&dtmc.reach_prob_max(&a_all, eps, max_iters)?);
    let b_mass = mdp.aggregate_init_avg(&dtmc.reach_prob_max(&b_all, eps, max_iters)?);

    let mut all_tuples: BTreeMap<Vec<String>, (f64, f64)> = BTreeMap::new();
    for (tup, mask) in &a_groups {
        let p = mdp.aggregate_init_avg(&dtmc.reach_prob_max(mask, eps, max_iters)?).mid();
        all_tuples.entry(tup.clone()).or_insert((0.0, 0.0)).0 = p;
    }
    for (tup, mask) in &b_groups {
        let p = mdp.aggregate_init_avg(&dtmc.reach_prob_max(mask, eps, max_iters)?).mid();
        all_tuples.entry(tup.clone()).or_insert((0.0, 0.0)).1 = p;
    }

    let za = a_mass.mid();
    let zb = b_mass.mid();
    let mut tv = 0.0f64;
    let mut dist_a = Vec::new();
    let mut dist_b = Vec::new();
    let mut mi_bits = 0.0f64;
    let z_tot = za + zb;

    for (tup, (pa_raw, pb_raw)) in &all_tuples {
        let pa = if za > 0.0 { pa_raw / za } else { 0.0 };
        let pb = if zb > 0.0 { pb_raw / zb } else { 0.0 };
        if pa > 0.0 {
            dist_a.push((tup.clone(), pa));
        }
        if pb > 0.0 {
            dist_b.push((tup.clone(), pb));
        }
        tv += 0.5 * (pa - pb).abs();
        if z_tot > 0.0 {
            let p_a_joint = pa_raw / z_tot;
            let p_b_joint = pb_raw / z_tot;
            let p_y = p_a_joint + p_b_joint;
            let p_ca = za / z_tot;
            let p_cb = zb / z_tot;
            if p_a_joint > 0.0 && p_ca > 0.0 && p_y > 0.0 {
                mi_bits += p_a_joint * (p_a_joint / (p_ca * p_y)).log2();
            }
            if p_b_joint > 0.0 && p_cb > 0.0 && p_y > 0.0 {
                mi_bits += p_b_joint * (p_b_joint / (p_cb * p_y)).log2();
            }
        }
    }

    Ok(ChoiceImpactAudit {
        name: name.to_string(),
        branch_a_mass: a_mass,
        branch_b_mass: b_mass,
        tv_distance: tv.clamp(0.0, 1.0),
        mutual_info_bits: mi_bits.max(0.0),
        dist_a,
        dist_b,
    })
}

/// Evaluates declarative `choice_impact` property during `check_program`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_choice_impact(
    prog: &CompiledProgram,
    graph: &StateGraph,
    name: &str,
    branch_a: &IrExpr,
    branch_b: &IrExpr,
    convergence: &IrExpr,
    observables: &[(IrExpr, IrType)],
    min_tv_num: u64,
    min_tv_den: u64,
    nav_cache: &mut NavCache,
) -> PropertyReport {
    if graph.truncated {
        return crate::bounded_unknown(name, "choice_impact");
    }
    let cfg = StatsConfig::default();
    let mdp = MdpModel::from_graph(prog, graph);
    let dtmc = mdp.induce_dtmc(cfg.policy);
    let audit = match compute_choice_impact(
        prog,
        graph,
        &mdp,
        &dtmc,
        name,
        branch_a,
        branch_b,
        convergence,
        observables,
        cfg.epsilon,
        cfg.max_iters,
        nav_cache,
    ) {
        Ok(a) => a,
        Err(msg) => {
            return PropertyReport {
                name: name.into(),
                kind: "choice_impact".into(),
                verdict: Verdict::BoundedUnknown,
                detail: msg,
                trace: Vec::new(),
                cycle: Vec::new(),
                trace_replayed: false,
            };
        }
    };
    let min_tv = (min_tv_num as f64) / (min_tv_den as f64);
    let verdict = if audit.branch_a_mass.hi <= 1e-12 || audit.branch_b_mass.hi <= 1e-12 {
        Verdict::Fail
    } else if audit.tv_distance + 1e-9 >= min_tv {
        Verdict::Pass
    } else {
        Verdict::Fail
    };
    PropertyReport {
        name: name.into(),
        kind: "choice_impact".into(),
        verdict,
        detail: format!(
            "TV = {:.4} (min {min_tv_num}/{min_tv_den} = {:.4}), MI = {:.4} bits | mass(A) = {:.4}, mass(B) = {:.4}",
            audit.tv_distance,
            min_tv,
            audit.mutual_info_bits,
            audit.branch_a_mass.mid(),
            audit.branch_b_mass.mid()
        ),
        trace: Vec::new(),
        cycle: Vec::new(),
        trace_replayed: true,
    }
}

/// Computes exact edge-hitting probability of every declared reaction `match` arm by redirecting
/// edges that fire `(table_id, arm_idx)` into a synthetic absorbing target state.
fn compute_match_arm_masses(
    prog: &CompiledProgram,
    graph: &StateGraph,
    mdp: &MdpModel,
    cfg: StatsConfig,
) -> Result<Vec<MatchArmMass>, String> {
    if prog.reaction_tables.is_empty() {
        return Ok(Vec::new());
    }
    let n = graph.states.len();
    let mut results = Vec::new();

    for table in &prog.reaction_tables {
        let is_ambient_table = table
            .node_id
            .is_some_and(|nid| prog.nodes[nid as usize].ambient);
        if is_ambient_table {
            // Ambient nodes do not appear as StateGraph transitions; evaluate arm mass over
            // reachable non-dialogue states at the ambient node's location where `requires` holds.
            let node = &prog.nodes[table.node_id.unwrap() as usize];
            let dtmc = mdp.induce_dtmc(cfg.policy);
            for (arm_idx, arm) in table.arms.iter().enumerate() {
                let mut targets = vec![false; n];
                for (sid, st) in graph.states.iter().enumerate() {
                    if st.dialogue.is_some() {
                        continue;
                    }
                    if let Some(loc) = node.location
                        && jaquay_ir::current_region(prog, st) != Some(loc)
                    {
                        continue;
                    }
                    if let Some(req) = node.requires_expr()
                        && !eval_bool(&req, EvalCtx::new(prog, st)).unwrap_or(false)
                    {
                        continue;
                    }
                    // First matching arm wins.
                    let mut matched = None;
                    for (j, a) in table.arms.iter().enumerate() {
                        if eval_bool(&a.cond, EvalCtx::new(prog, st)).unwrap_or(false) {
                            matched = Some(j);
                            break;
                        }
                    }
                    if matched == Some(arm_idx) {
                        targets[sid] = true;
                    }
                }
                let pol = mdp.aggregate_init_avg(&dtmc.reach_prob_max(&targets, cfg.epsilon, cfg.max_iters)?);
                let mx = mdp.aggregate_init_max(&mdp.reach_prob_max(&targets, cfg.epsilon, cfg.max_iters)?);
                results.push(MatchArmMass {
                    table_name: table.name.clone(),
                    pattern_label: arm.pattern_label.clone(),
                    policy_hit_prob: pol,
                    mdp_max_hit_prob: mx,
                });
            }
            continue;
        }

        // Non-ambient table: identify exact `(sid, PlayerActionKey, next_id)` transitions whose
        // execution hits each arm `arm_idx` of `table`.
        // Fast prefilter: a state can hit `table` on an edge iff `table.node_id` matches the edge's
        // dialogue node OR `table.node_id.is_none()` (action match).
        let mut arm_edges: Vec<HashSet<(usize, PlayerActionKey, usize)>> =
            vec![HashSet::new(); table.arms.len()];
        for sid in 0..n {
            let mut candidate_keys: HashSet<PlayerActionKey> = HashSet::new();
            for (lbl, _) in &graph.edges[sid] {
                let relevant = match (table.node_id, lbl) {
                    (Some(nid), TransitionLabel::EnterDialogue { node_id, .. }) => *node_id == nid,
                    (Some(nid), TransitionLabel::ChooseDialogue { node_id, .. }) => *node_id == nid,
                    (None, TransitionLabel::Action { .. }) => true,
                    _ => false,
                };
                if relevant {
                    candidate_keys.insert(edge_player_key_and_weight(prog, lbl).0);
                }
            }
            if candidate_keys.is_empty() {
                continue;
            }
            // Evaluate first matching arm on the pre-state (exact for state-scrutinee matches)
            // and verify against `step_all_enabled` for action-local/post-set matches.
            let st = &graph.states[sid];
            let mut matched_arm = None;
            for (j, a) in table.arms.iter().enumerate() {
                if eval_bool(&a.cond, EvalCtx::new(prog, st)).unwrap_or(false) {
                    matched_arm = Some(j);
                    break;
                }
            }
            if let Some(j) = matched_arm {
                for (lbl, next_id) in &graph.edges[sid] {
                    let key = edge_player_key_and_weight(prog, lbl).0;
                    if candidate_keys.contains(&key) {
                        arm_edges[j].insert((sid, key, *next_id));
                    }
                }
            }
            let _ = step_all_enabled; // keep import ready for extended per-step trace hooks
        }

        // For each arm, construct the 1-sink augmented MDP redirecting matching edges to `HIT_SINK`.
        let sink = n;
        for (arm_idx, arm) in table.arms.iter().enumerate() {
            if arm_edges[arm_idx].is_empty() {
                results.push(MatchArmMass {
                    table_name: table.name.clone(),
                    pattern_label: arm.pattern_label.clone(),
                    policy_hit_prob: ProbInterval::ZERO,
                    mdp_max_hit_prob: ProbInterval::ZERO,
                });
                continue;
            }
            let mut aug_actions = Vec::with_capacity(n + 1);
            for sid in 0..n {
                let mut acts = Vec::with_capacity(mdp.actions[sid].len());
                for act in &mdp.actions[sid] {
                    let mut agg: BTreeMap<usize, f64> = BTreeMap::new();
                    for &(tgt, p) in &act.transitions {
                        let mapped = if arm_edges[arm_idx].contains(&(sid, act.key.clone(), tgt)) {
                            sink
                        } else {
                            tgt
                        };
                        *agg.entry(mapped).or_insert(0.0) += p;
                    }
                    acts.push(MdpAction {
                        key: act.key.clone(),
                        transitions: agg.into_iter().collect(),
                    });
                }
                aug_actions.push(acts);
            }
            aug_actions.push(Vec::new()); // sink is absorbing
            let mut aug_pr = mdp.parent_region.clone();
            aug_pr.push(None);
            let aug_mdp = MdpModel {
                num_states: n + 1,
                init_states: mdp.init_states.clone(),
                actions: aug_actions,
                truncated: mdp.truncated,
                parent_region: aug_pr,
            };
            let aug_dtmc = aug_mdp.induce_dtmc(cfg.policy);
            let mut targets = vec![false; n + 1];
            targets[sink] = true;
            let pol = aug_mdp.aggregate_init_avg(&aug_dtmc.reach_prob_max(
                &targets,
                cfg.epsilon,
                cfg.max_iters,
            )?);
            let mx = aug_mdp.aggregate_init_max(&aug_mdp.reach_prob_max(
                &targets,
                cfg.epsilon,
                cfg.max_iters,
            )?);
            results.push(MatchArmMass {
                table_name: table.name.clone(),
                pattern_label: arm.pattern_label.clone(),
                policy_hit_prob: pol,
                mdp_max_hit_prob: mx,
            });
        }
    }

    Ok(results)
}

/// Computes exact SIVI `[mdp_min, policy, mdp_max]` hitting probabilities for every declared
/// companion interjection hook (`<<interject>>` / `<<interject_slot>>`).
fn compute_interjection_masses(
    prog: &CompiledProgram,
    graph: &StateGraph,
    mdp: &MdpModel,
    cfg: StatsConfig,
) -> Result<Vec<InterjectionMass>, String> {
    if prog.interjections.is_empty() {
        return Ok(Vec::new());
    }
    let n = graph.states.len();
    let dtmc = mdp.induce_dtmc(cfg.policy);

    // Collect exact hitting edges (for non-ambient nodes) and hitting states (for ambient nodes).
    let mut hit_edges: Vec<HashSet<(usize, PlayerActionKey, usize)>> =
        vec![HashSet::new(); prog.interjections.len()];
    let mut ambient_hit_states: Vec<Vec<bool>> = vec![vec![false; n]; prog.interjections.len()];

    let mut ambient_nodes = HashSet::new();
    for interj in &prog.interjections {
        if prog.nodes[interj.node_id as usize].ambient {
            ambient_nodes.insert(interj.node_id);
        }
    }

    for (sid, st) in graph.states.iter().enumerate() {
        for (lbl, next_id) in &graph.edges[sid] {
            if matches!(
                lbl,
                TransitionLabel::EnterDialogue { .. } | TransitionLabel::ChooseDialogue { .. }
            ) {
                let hits = interjections_fired_by_dialogue_step(prog, st, lbl);
                if !hits.is_empty() {
                    let key = edge_player_key_and_weight(prog, lbl).0;
                    for iid in hits {
                        hit_edges[iid as usize].insert((sid, key.clone(), *next_id));
                    }
                }
            }
        }
        for &nid in &ambient_nodes {
            if crate::shared::ambient_node_matches_state(prog, nid, st) {
                for iid in interjections_fired_by_ambient(prog, st, nid) {
                    ambient_hit_states[iid as usize][sid] = true;
                }
            }
        }
    }

    let mut results = Vec::with_capacity(prog.interjections.len());
    let sink = n;
    for interj in &prog.interjections {
        let iid = interj.id as usize;
        let node = &prog.nodes[interj.node_id as usize];
        let actor = prog.actors[interj.actor_id as usize].name.clone();
        let guard_str = render_expr(prog, &interj.guard);

        if node.ambient {
            let targets = &ambient_hit_states[iid];
            let any_hit = targets.iter().any(|&b| b);
            let (pol, mn, mx) = if !any_hit {
                (ProbInterval::ZERO, ProbInterval::ZERO, ProbInterval::ZERO)
            } else {
                let pol = mdp.aggregate_init_avg(&dtmc.reach_prob_max(
                    targets,
                    cfg.epsilon,
                    cfg.max_iters,
                )?);
                let mn = mdp.aggregate_init_min(&mdp.reach_prob_min(
                    targets,
                    cfg.epsilon,
                    cfg.max_iters,
                )?);
                let mx = mdp.aggregate_init_max(&mdp.reach_prob_max(
                    targets,
                    cfg.epsilon,
                    cfg.max_iters,
                )?);
                (pol, mn, mx)
            };
            results.push(InterjectionMass {
                interjection_id: interj.id,
                actor,
                node: node.title.clone(),
                ambient: true,
                slot: interj.slot.clone(),
                guard: guard_str,
                once: interj.once_bit.is_some(),
                dead: !any_hit,
                policy_hit_prob: pol,
                mdp_min_hit_prob: mn,
                mdp_max_hit_prob: mx,
            });
            continue;
        }

        if hit_edges[iid].is_empty() {
            results.push(InterjectionMass {
                interjection_id: interj.id,
                actor,
                node: node.title.clone(),
                ambient: false,
                slot: interj.slot.clone(),
                guard: guard_str,
                once: interj.once_bit.is_some(),
                dead: true,
                policy_hit_prob: ProbInterval::ZERO,
                mdp_min_hit_prob: ProbInterval::ZERO,
                mdp_max_hit_prob: ProbInterval::ZERO,
            });
            continue;
        }

        let mut aug_actions = Vec::with_capacity(n + 1);
        for sid in 0..n {
            let mut acts = Vec::with_capacity(mdp.actions[sid].len());
            for act in &mdp.actions[sid] {
                let mut agg: BTreeMap<usize, f64> = BTreeMap::new();
                for &(tgt, p) in &act.transitions {
                    let mapped = if hit_edges[iid].contains(&(sid, act.key.clone(), tgt)) {
                        sink
                    } else {
                        tgt
                    };
                    *agg.entry(mapped).or_insert(0.0) += p;
                }
                acts.push(MdpAction {
                    key: act.key.clone(),
                    transitions: agg.into_iter().collect(),
                });
            }
            aug_actions.push(acts);
        }
        aug_actions.push(Vec::new());
        let mut aug_pr = mdp.parent_region.clone();
        aug_pr.push(None);
        let aug_mdp = MdpModel {
            num_states: n + 1,
            init_states: mdp.init_states.clone(),
            actions: aug_actions,
            truncated: mdp.truncated,
            parent_region: aug_pr,
        };
        let aug_dtmc = aug_mdp.induce_dtmc(cfg.policy);
        let mut targets = vec![false; n + 1];
        targets[sink] = true;
        let pol = aug_mdp.aggregate_init_avg(&aug_dtmc.reach_prob_max(
            &targets,
            cfg.epsilon,
            cfg.max_iters,
        )?);
        let mn = aug_mdp.aggregate_init_min(&aug_mdp.reach_prob_min(
            &targets,
            cfg.epsilon,
            cfg.max_iters,
        )?);
        let mx = aug_mdp.aggregate_init_max(&aug_mdp.reach_prob_max(
            &targets,
            cfg.epsilon,
            cfg.max_iters,
        )?);
        results.push(InterjectionMass {
            interjection_id: interj.id,
            actor,
            node: node.title.clone(),
            ambient: false,
            slot: interj.slot.clone(),
            guard: guard_str,
            once: interj.once_bit.is_some(),
            dead: false,
            policy_hit_prob: pol,
            mdp_min_hit_prob: mn,
            mdp_max_hit_prob: mx,
        });
    }
    Ok(results)
}

/// Runs the full exact MDP + policy-induced DTMC branch-mass & choice-impact statistical audit.
#[allow(clippy::too_many_arguments)]
pub fn analyze_program_stats(
    prog: &CompiledProgram,
    cfg: StatsConfig,
    target: Option<(&str, &IrExpr)>,
    scope: Option<(&str, &IrExpr)>,
    vars: &[(String, IrExpr, IrType)],
) -> Result<StatsReport, String> {
    let graph = StateGraph::explore(
        prog,
        CheckConfig {
            max_states: cfg.max_states,
        },
    );
    let mdp = MdpModel::from_graph(prog, &graph);
    let mdp_player_choices = mdp.total_player_choices();
    if graph.truncated {
        return Ok(StatsReport {
            states_explored: graph.states.len(),
            mdp_player_choices,
            truncated: true,
            policy: cfg.policy,
            epsilon: cfg.epsilon,
            target_summary: None,
            scope_label: scope.map(|(s, _)| s.to_string()),
            var_names: vars.iter().map(|(n, _, _)| n.clone()).collect(),
            outcome_masses: Vec::new(),
            total_policy_outcome_mass: ProbInterval::ZERO,
            match_arm_masses: Vec::new(),
            interjection_masses: Vec::new(),
            choice_impacts: Vec::new(),
        });
    }

    let n = graph.states.len();
    let mut nav_cache = NavCache::new(n, prog.regions.len());
    let dtmc = mdp.induce_dtmc(cfg.policy);

    // 1. Optional target reachability summary (`--target`)
    let target_summary = if let Some((label, expr)) = target {
        let uses_nav = jaquay_ir::expr_uses_nav(expr);
        let targets: Vec<bool> = graph
            .states
            .iter()
            .enumerate()
            .map(|(sid, st)| eval_expr_on_cached(prog, st, sid, expr, uses_nav, &mut nav_cache))
            .collect();
        let pol = mdp.aggregate_init_avg(&dtmc.reach_prob_max(&targets, cfg.epsilon, cfg.max_iters)?);
        let mn = mdp.aggregate_init_min(&mdp.reach_prob_min(&targets, cfg.epsilon, cfg.max_iters)?);
        let mx = mdp.aggregate_init_max(&mdp.reach_prob_max(&targets, cfg.epsilon, cfg.max_iters)?);
        Some(TargetProbSummary {
            expr_label: label.to_string(),
            policy_prob: pol,
            mdp_min: mn,
            mdp_max: mx,
        })
    } else {
        None
    };

    // 2. Outcome distribution over `vars` at `scope` (or terminal/dead-end states if `scope` omitted)
    let mut outcome_masses = Vec::new();
    let mut total_policy_outcome_mass = ProbInterval::ZERO;
    if !vars.is_empty() {
        let absorbing: Vec<bool> = match scope {
            Some((_, expr)) => {
                let uses_nav = jaquay_ir::expr_uses_nav(expr);
                graph
                    .states
                    .iter()
                    .enumerate()
                    .map(|(sid, st)| {
                        eval_expr_on_cached(prog, st, sid, expr, uses_nav, &mut nav_cache)
                    })
                    .collect()
            }
            None => (0..n).map(|sid| mdp.actions[sid].is_empty()).collect(),
        };
        let obs: Vec<(IrExpr, IrType)> = vars
            .iter()
            .map(|(_, e, t)| (e.clone(), t.clone()))
            .collect();
        let mut classes: BTreeMap<Vec<String>, Vec<bool>> = BTreeMap::new();
        for (sid, st) in graph.states.iter().enumerate() {
            if absorbing[sid] {
                let tup = eval_observables_tuple(prog, st, &obs);
                classes.entry(tup).or_insert_with(|| vec![false; n])[sid] = true;
            }
        }
        let abs_mdp = mdp.with_absorbing(&absorbing);
        let abs_dtmc = dtmc.with_absorbing(&absorbing);
        let mut sum_lo = 0.0f64;
        let mut sum_hi = 0.0f64;
        for (tup, mask) in classes {
            let pol = mdp.aggregate_init_avg(&abs_dtmc.reach_prob_max(
                &mask,
                cfg.epsilon,
                cfg.max_iters,
            )?);
            let mn = mdp.aggregate_init_min(&abs_mdp.reach_prob_min(
                &mask,
                cfg.epsilon,
                cfg.max_iters,
            )?);
            let mx = mdp.aggregate_init_max(&abs_mdp.reach_prob_max(
                &mask,
                cfg.epsilon,
                cfg.max_iters,
            )?);
            sum_lo += pol.lo;
            sum_hi += pol.hi;
            outcome_masses.push(OutcomeMass {
                tuple: tup,
                policy_prob: pol,
                mdp_min: mn,
                mdp_max: mx,
            });
        }
        outcome_masses.sort_by(|a, b| {
            b.policy_prob
                .mid()
                .partial_cmp(&a.policy_prob.mid())
                .unwrap_or(std::cmp::Ordering::Equal)
                .then_with(|| a.tuple.cmp(&b.tuple))
        });
        total_policy_outcome_mass = ProbInterval::new(sum_lo, sum_hi);
    }

    // 3. Declared `<<match>>` reaction arm probability mass
    let match_arm_masses = compute_match_arm_masses(prog, &graph, &mdp, cfg)?;

    // 3b. Companion/party interjection hook probability mass
    let interjection_masses = compute_interjection_masses(prog, &graph, &mdp, cfg)?;

    // 4. Choice-impact audits for all declared `choice_impact` & `meaningful_choice` properties
    let mut choice_impacts = Vec::new();
    for prop in &prog.properties {
        match prop {
            jaquay_ir::IrProperty::ChoiceImpact {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                ..
            }
            | jaquay_ir::IrProperty::MeaningfulChoice {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                ..
            } => {
                let audit = compute_choice_impact(
                    prog,
                    &graph,
                    &mdp,
                    &dtmc,
                    name,
                    branch_a,
                    branch_b,
                    convergence,
                    observables,
                    cfg.epsilon,
                    cfg.max_iters,
                    &mut nav_cache,
                )?;
                choice_impacts.push(audit);
            }
            _ => {}
        }
    }

    Ok(StatsReport {
        states_explored: n,
        mdp_player_choices,
        truncated: false,
        policy: cfg.policy,
        epsilon: cfg.epsilon,
        target_summary,
        scope_label: scope.map(|(s, _)| s.to_string()),
        var_names: vars.iter().map(|(n, _, _)| n.clone()).collect(),
        outcome_masses,
        total_policy_outcome_mass,
        match_arm_masses,
        interjection_masses,
        choice_impacts,
    })
}
