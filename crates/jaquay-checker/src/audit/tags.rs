//! Named zero-state-cost state predicate (`tag`) reachability, probability mass,
//! pairwise co-occurrence, and dialogue-reaction audit (`jaquay tags`, Issue #19).
//!
//! Enforces Hard-Core Invariants:
//! - **I-Tag1:** Tags add zero state bits to `WorldState` or ROBBD exploration.
//! - **I-Tag4:** Exact reachability (`dead == true` iff `!truncated && reachable_states == 0`),
//!   Sound Interval Value Iteration `[min, policy, max]` hitting-probability bracketing,
//!   exact symmetric pairwise co-occurrence counts/fractions, verified witness traces,
//!   and fail-closed truncation when `max_states` is exceeded.

use crate::shared::{ambient_node_matches_state, collect_node_reads, verify_witness};
use crate::stats::{MdpModel, PolicyKind, ProbInterval};
use crate::{CheckOptions, NavCache, StateGraph, TraceStep, eval_expr_on_cached};
use jaquay_ir::{
    BitSet256, CompiledProgram, TransitionLabel, expr_uses_nav, interjections_fired_by_ambient,
    interjections_fired_by_dialogue_step, render_expr,
};
use serde::{Deserialize, Serialize};

/// Configuration for the `jaquay tags` audit.
#[derive(Debug, Clone, Copy)]
pub struct TagsConfig {
    pub max_states: usize,
    pub epsilon: f64,
    pub max_iters: usize,
    pub policy: PolicyKind,
}

impl Default for TagsConfig {
    fn default() -> Self {
        Self {
            max_states: 100_000,
            epsilon: 1e-9,
            max_iters: 100_000,
            policy: PolicyKind::Uniform,
        }
    }
}

/// How a dialogue or `ambient` node reacts to a declared `tag`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TagReactionKind {
    /// The node's AST explicitly names the tag (or another tag that depends on it) in `requires:` or body.
    Direct,
    /// The node does not name the tag, is enterable/active on at least one reachable tagged state,
    /// and its sound static read-mask covers every state variable read by the tag.
    Implicit,
}

/// One dialogue or `ambient` node that reacts to a tag.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TagNodeReaction {
    pub node: String,
    pub ambient: bool,
    pub kind: TagReactionKind,
}

/// One companion interjection hook (`<<interject>>` / `<<interject_slot>>`) that reacts to a tag.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TagInterjectionReaction {
    pub interjection_id: u16,
    pub actor: String,
    pub node: String,
    pub ambient: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub slot: Option<String>,
    pub kind: TagReactionKind,
    pub reachable: bool,
}

/// Per-tag audit entry in [`TagsReport`].
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TagAuditEntry {
    pub name: String,
    pub expr: String,
    pub read_vars: Vec<String>,
    pub snapshot_compatible: bool,
    #[serde(default)]
    pub line: usize,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub source_file: Option<String>,
    pub reachable_states: usize,
    pub reachable_fraction: f64,
    /// `true` iff `!truncated && reachable_states == 0`.
    pub dead: bool,
    /// Exact DTMC policy hitting probability `P_policy(F tag)` (`None` when truncated).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub policy_prob: Option<ProbInterval>,
    /// Exact MDP minimum hitting probability `P_min(F tag)` (`None` when truncated).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mdp_min: Option<ProbInterval>,
    /// Exact MDP maximum hitting probability `P_max(F tag)` (`None` when truncated).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mdp_max: Option<ProbInterval>,
    pub reacting_nodes: Vec<TagNodeReaction>,
    /// Companion interjection hooks reacting to this tag (direct reference or guard read coverage).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub reacting_interjections: Vec<TagInterjectionReaction>,
    /// `true` iff `reachable_states > 0 && reacting_nodes.is_empty() && reacting_interjections.is_empty()`.
    pub zero_reactions: bool,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
}

/// Exact pairwise co-occurrence entry for `(tag_a, tag_b)` over explored reachable states.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TagPairCooccurrence {
    pub tag_a: String,
    pub tag_b: String,
    pub both_states: usize,
    /// `both_states / states(tag_a)` (`0.0` if `states(tag_a) == 0`).
    pub fraction_of_a: f64,
    /// `both_states / states(tag_b)` (`0.0` if `states(tag_b) == 0`).
    pub fraction_of_b: f64,
    /// `both_states / states_explored` (`0.0` if `states_explored == 0`).
    pub fraction_of_reachable: f64,
}

/// Full deterministic `jaquay tags` audit report.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TagsReport {
    pub states_explored: usize,
    pub truncated: bool,
    pub policy: PolicyKind,
    pub epsilon: f64,
    pub tags: Vec<TagAuditEntry>,
    /// Pairwise co-occurrence for every unordered pair `i <= j` in declaration order.
    pub cooccurrence: Vec<TagPairCooccurrence>,
}

/// Audits all declared `tag` predicates in `prog` for reachability, MDP/policy hitting
/// probabilities, pairwise co-occurrence, and regular/`ambient` dialogue node reactions.
pub fn audit_tags(prog: &CompiledProgram, cfg: TagsConfig) -> Result<TagsReport, String> {
    if !cfg.epsilon.is_finite() || cfg.epsilon <= 0.0 || cfg.epsilon >= 1.0 {
        return Err("tags config invalid: epsilon must be finite in (0, 1)".into());
    }
    if cfg.max_iters == 0 {
        return Err("tags config invalid: max_iters must be > 0".into());
    }

    // Disable symmetry & POR so per-state tag masks, witness traces, and probabilities are exact.
    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    let n = graph.states.len();

    if prog.tags.is_empty() {
        return Ok(TagsReport {
            states_explored: n,
            truncated: graph.truncated,
            policy: cfg.policy,
            epsilon: cfg.epsilon,
            tags: Vec::new(),
            cooccurrence: Vec::new(),
        });
    }

    let mut nav_cache = NavCache::new(n, prog.regions.len());
    let num_tags = prog.tags.len();

    // Evaluate every tag over every explored state once.
    let mut tag_masks: Vec<Vec<bool>> = Vec::with_capacity(num_tags);
    let mut tag_counts: Vec<usize> = Vec::with_capacity(num_tags);
    let mut first_witness_sid: Vec<Option<usize>> = Vec::with_capacity(num_tags);
    for tag in &prog.tags {
        let uses_nav = expr_uses_nav(&tag.expr);
        let mut mask = Vec::with_capacity(n);
        let mut count = 0usize;
        let mut first = None;
        for (sid, st) in graph.states.iter().enumerate() {
            let holds = eval_expr_on_cached(prog, st, sid, &tag.expr, uses_nav, &mut nav_cache);
            if holds {
                count += 1;
                if first.is_none() {
                    first = Some(sid);
                }
            }
            mask.push(holds);
        }
        tag_masks.push(mask);
        tag_counts.push(count);
        first_witness_sid.push(first);
    }

    // Fail-closed on truncation: never compute or claim exact MDP/policy probabilities or [DEAD].
    let (mdp_opt, dtmc_opt) = if graph.truncated {
        (None, None)
    } else {
        let mdp = MdpModel::from_graph(prog, &graph);
        let dtmc = mdp.induce_dtmc(cfg.policy);
        (Some(mdp), Some(dtmc))
    };

    // Precompute sound static read-masks and active/enterable state bitsets per dialogue node.
    let node_read_masks: Vec<BitSet256> = (0..prog.nodes.len())
        .map(|nid| collect_node_reads(prog, nid as u16))
        .collect();

    let mut node_active_states: Vec<Vec<bool>> = Vec::with_capacity(prog.nodes.len());
    for (nid, node) in prog.nodes.iter().enumerate() {
        let nid_u16 = nid as u16;
        let mut active = vec![false; n];
        if node.ambient {
            for (sid, st) in graph.states.iter().enumerate() {
                if ambient_node_matches_state(prog, nid_u16, st) {
                    active[sid] = true;
                }
            }
        } else {
            for (sid, st) in graph.states.iter().enumerate() {
                if st.dialogue.as_ref().is_some_and(|d| d.node_id == nid_u16)
                    || graph.edges[sid].iter().any(|(lbl, _)| {
                        matches!(lbl, TransitionLabel::EnterDialogue { node_id, .. } if *node_id == nid_u16)
                    })
                {
                    active[sid] = true;
                }
            }
        }
        node_active_states.push(active);
    }

    // Precompute exact per-interjection reachability & firing states over the explored graph.
    let mut interj_fired_states: Vec<Vec<bool>> =
        vec![vec![false; n]; prog.interjections.len()];
    if !prog.interjections.is_empty() {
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
                    for iid in interjections_fired_by_dialogue_step(prog, st, lbl) {
                        interj_fired_states[iid as usize][sid] = true;
                    }
                }
            }
            for &nid in &ambient_interj_nodes {
                if ambient_node_matches_state(prog, nid, st) {
                    for iid in interjections_fired_by_ambient(prog, st, nid) {
                        interj_fired_states[iid as usize][sid] = true;
                    }
                }
            }
        }
    }
    let interj_reachable: Vec<bool> = interj_fired_states
        .iter()
        .map(|m| m.iter().any(|&b| b))
        .collect();

    let mut entries = Vec::with_capacity(num_tags);
    for (ti, tag) in prog.tags.iter().enumerate() {
        let mask = &tag_masks[ti];
        let count = tag_counts[ti];
        let reachable_fraction = if n == 0 {
            0.0
        } else {
            count as f64 / n as f64
        };
        let dead = !graph.truncated && count == 0;

        let (policy_prob, mdp_min, mdp_max) = if let (Some(mdp), Some(dtmc)) = (&mdp_opt, &dtmc_opt) {
            let pol = mdp.aggregate_init_avg(&dtmc.reach_prob_max(mask, cfg.epsilon, cfg.max_iters)?);
            let mn = mdp.aggregate_init_min(&mdp.reach_prob_min(mask, cfg.epsilon, cfg.max_iters)?);
            let mx = mdp.aggregate_init_max(&mdp.reach_prob_max(mask, cfg.epsilon, cfg.max_iters)?);
            (Some(pol), Some(mn), Some(mx))
        } else {
            (None, None, None)
        };

        let mut reacting_nodes = Vec::new();
        for (nid, node) in prog.nodes.iter().enumerate() {
            if node.direct_tag_refs.binary_search(&tag.id).is_ok() {
                reacting_nodes.push(TagNodeReaction {
                    node: node.title.clone(),
                    ambient: node.ambient,
                    kind: TagReactionKind::Direct,
                });
            } else if !tag.read_vars.is_empty()
                && tag.read_vars.is_subset_of(node_read_masks[nid])
                && (0..n).any(|sid| mask[sid] && node_active_states[nid][sid])
            {
                reacting_nodes.push(TagNodeReaction {
                    node: node.title.clone(),
                    ambient: node.ambient,
                    kind: TagReactionKind::Implicit,
                });
            }
        }

        let mut reacting_interjections = Vec::new();
        for interj in &prog.interjections {
            let node = &prog.nodes[interj.node_id as usize];
            let actor = &prog.actors[interj.actor_id as usize].name;
            let iid = interj.id as usize;
            if interj.direct_tag_refs.binary_search(&tag.id).is_ok() {
                reacting_interjections.push(TagInterjectionReaction {
                    interjection_id: interj.id,
                    actor: actor.clone(),
                    node: node.title.clone(),
                    ambient: node.ambient,
                    slot: interj.slot.clone(),
                    kind: TagReactionKind::Direct,
                    reachable: interj_reachable[iid],
                });
            } else if !tag.read_vars.is_empty()
                && tag.read_vars.is_subset_of(interj.guard.read_var_mask())
                && (0..n).any(|sid| mask[sid] && interj_fired_states[iid][sid])
            {
                reacting_interjections.push(TagInterjectionReaction {
                    interjection_id: interj.id,
                    actor: actor.clone(),
                    node: node.title.clone(),
                    ambient: node.ambient,
                    slot: interj.slot.clone(),
                    kind: TagReactionKind::Implicit,
                    reachable: interj_reachable[iid],
                });
            }
        }

        let zero_reactions =
            count > 0 && reacting_nodes.is_empty() && reacting_interjections.is_empty();

        let (witness_trace, trace_replayed) = match first_witness_sid[ti] {
            Some(sid) => verify_witness(prog, &graph, sid),
            None => (Vec::new(), false),
        };

        let read_vars: Vec<String> = tag
            .read_vars
            .iter_ones()
            .filter_map(|vid| prog.vars.get(vid as usize).map(|v| v.name.clone()))
            .collect();

        entries.push(TagAuditEntry {
            name: tag.name.clone(),
            expr: render_expr(prog, &tag.expr),
            read_vars,
            snapshot_compatible: tag.snapshot_compatible,
            line: tag.line,
            source_file: tag.source_file.clone(),
            reachable_states: count,
            reachable_fraction,
            dead,
            policy_prob,
            mdp_min,
            mdp_max,
            reacting_nodes,
            reacting_interjections,
            zero_reactions,
            witness_trace,
            trace_replayed,
        });
    }

    // Exact pairwise co-occurrence matrix (all unordered pairs i <= j).
    let mut cooccurrence = Vec::with_capacity(num_tags * (num_tags + 1) / 2);
    for i in 0..num_tags {
        for j in i..num_tags {
            let both_states = if i == j {
                tag_counts[i]
            } else {
                tag_masks[i]
                    .iter()
                    .zip(tag_masks[j].iter())
                    .filter(|&(&a, &b)| a && b)
                    .count()
            };
            let fraction_of_a = if tag_counts[i] == 0 {
                0.0
            } else {
                both_states as f64 / tag_counts[i] as f64
            };
            let fraction_of_b = if tag_counts[j] == 0 {
                0.0
            } else {
                both_states as f64 / tag_counts[j] as f64
            };
            let fraction_of_reachable = if n == 0 {
                0.0
            } else {
                both_states as f64 / n as f64
            };
            cooccurrence.push(TagPairCooccurrence {
                tag_a: prog.tags[i].name.clone(),
                tag_b: prog.tags[j].name.clone(),
                both_states,
                fraction_of_a,
                fraction_of_b,
                fraction_of_reachable,
            });
        }
    }

    Ok(TagsReport {
        states_explored: n,
        truncated: graph.truncated,
        policy: cfg.policy,
        epsilon: cfg.epsilon,
        tags: entries,
        cooccurrence,
    })
}
