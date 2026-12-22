//! Narrative profiler data computation for `jaquay graph --format html` (Issue #18).
//!
//! Computes exact, deterministic, checker-backed data structures for:
//! 1. NavMap & Dialogue Node Reactivity Heatmap (visit mass, unobserved entropy, wildcard absorption,
//!    top unused active variables),
//! 2. Choice -> Convergence -> Reaction Arm -> Ending/Tag Sankey alluvial flow,
//! 3. Clickable 1D–4D Reachable Matrix Grid (cells shaded by exact SIVI policy mass, badged as
//!    `Specialized`, `Wildcard`, `Unobserved`, or `Unreachable`, with replayed witness traces and
//!    parse-valid `<<match>>` and `ambient` snippets),
//! 4. Named `tag` and `blindspots` summaries.

use jaquay_checker::{
    BlindspotConfig, BlindspotReport, CheckOptions, CheckReport, ConsequenceDepthEntry,
    EmitCollapseAudit, MdpModel, PolicyKind, ProbInterval, StateGraph, StatsConfig, StatsReport,
    TagsConfig, TagsReport, TopologyLintReport, TraceStep, analyze_program_stats, audit_blindspots,
    audit_tags, lint_navmap_topology_on_graph,
};
use jaquay_ir::{
    BitSet256, CompiledProgram, EvalCtx, IrExpr, IrReactionTable, IrType, Value, WorldState,
    current_region, eval_bool, eval_expr,
};
use serde_json::{Value as JsonValue, json};
use std::collections::{BTreeMap, BTreeSet};

const MAX_CARTESIAN_GRID_CELLS: u128 = 256;
const MAX_MATRIX_VARS: usize = 4;

#[derive(Debug, Clone)]
pub struct ProfilerOptions {
    pub vars: Option<Vec<String>>,
    pub policy: PolicyKind,
    pub when_expr: Option<IrExpr>,
    pub when_display: Option<String>,
    pub max_states: usize,
    pub epsilon: f64,
}

impl Default for ProfilerOptions {
    fn default() -> Self {
        Self {
            vars: None,
            policy: PolicyKind::Uniform,
            when_expr: None,
            when_display: None,
            max_states: 100_000,
            epsilon: 1e-9,
        }
    }
}

#[derive(Debug, Clone)]
pub struct RegionHeatmapRow {
    pub region: String,
    pub reachable_states: usize,
    pub visit_mass: f64,
    pub visit_mass_lo: f64,
    pub visit_mass_hi: f64,
    pub active_var_count: usize,
    pub observed_active_var_count: usize,
    pub unobserved_var_ratio: f64,
    pub max_unobserved_entropy_bits: f64,
    pub wildcard_absorption_ratio: f64,
    pub unused_active_vars: Vec<String>,
    pub nodes: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct NodeHeatmapRow {
    pub node: String,
    pub ambient: bool,
    pub location: Option<String>,
    pub reachable_entry_states: usize,
    pub visit_mass: f64,
    pub world_entropy_bits: f64,
    pub unobserved_entropy_bits: f64,
    pub wildcard_absorption_ratio: f64,
    pub unused_active_vars: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct SankeyNode {
    pub id: String,
    pub label: String,
    pub col: usize,
    pub mass: f64,
    pub mdp_max: f64,
    pub status: String,
    pub detail: String,
}

#[derive(Debug, Clone)]
pub struct SankeyLink {
    pub source: String,
    pub target: String,
    pub value: f64,
    pub mdp_max: f64,
    pub status: String,
    pub label: String,
}

#[derive(Debug, Clone)]
pub struct SankeyDiagram {
    pub mode: String,
    pub columns: Vec<String>,
    pub nodes: Vec<SankeyNode>,
    pub links: Vec<SankeyLink>,
}

#[derive(Debug, Clone)]
pub struct MatrixGridCell {
    pub tuple: Vec<String>,
    pub reachable: bool,
    pub state_count: usize,
    pub policy_mass: f64,
    pub policy_mass_lo: f64,
    pub policy_mass_hi: f64,
    pub mdp_max: f64,
    pub badge: String,
    pub witness_trace: Vec<TraceStep>,
    pub trace_replayed: bool,
    pub match_snippet: String,
    pub ambient_snippet: String,
}

#[derive(Debug, Clone)]
pub struct MatrixGridData {
    pub vars: Vec<String>,
    pub var_domains: Vec<Vec<String>>,
    pub cartesian_total: u128,
    pub cartesian_capped: bool,
    pub reachable_count: usize,
    pub specialized_count: usize,
    pub wildcard_count: usize,
    pub unobserved_count: usize,
    pub cells: Vec<MatrixGridCell>,
}

#[derive(Debug, Clone)]
pub struct TagProfileRow {
    pub name: String,
    pub reachable_states: usize,
    pub dead: bool,
    pub unreacted: bool,
    pub policy_mass: f64,
    pub mdp_min: f64,
    pub mdp_max: f64,
    pub reacting_nodes: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct WildcardTableRow {
    pub table_name: String,
    pub node_title: Option<String>,
    pub ambient: bool,
    pub total_reachable_tuples: usize,
    pub specialized_tuple_count: usize,
    pub wildcard_absorbed_count: usize,
    pub wildcard_pressure_ratio: f64,
    pub wasted_entropy_bits: f64,
    pub hit_mass: f64,
}

#[derive(Debug, Clone)]
pub struct NarrativeProfile {
    pub policy: String,
    pub truncated: bool,
    pub states_explored: usize,
    pub regions: Vec<RegionHeatmapRow>,
    pub nodes: Vec<NodeHeatmapRow>,
    pub sankey: SankeyDiagram,
    pub matrix: MatrixGridData,
    pub tags: Vec<TagProfileRow>,
    pub wildcard_tables: Vec<WildcardTableRow>,
    pub topology: Option<TopologyLintReport>,
    pub consequence_depth: Vec<ConsequenceDepthEntry>,
    pub emit_collapse: Vec<EmitCollapseAudit>,
}

impl NarrativeProfile {
    pub fn to_json(&self) -> JsonValue {
        json!({
            "policy": self.policy,
            "truncated": self.truncated,
            "states_explored": self.states_explored,
            "regions": self.regions.iter().map(|r| json!({
                "region": r.region,
                "reachable_states": r.reachable_states,
                "visit_mass": r.visit_mass,
                "visit_mass_lo": r.visit_mass_lo,
                "visit_mass_hi": r.visit_mass_hi,
                "active_var_count": r.active_var_count,
                "observed_active_var_count": r.observed_active_var_count,
                "unobserved_var_ratio": r.unobserved_var_ratio,
                "max_unobserved_entropy_bits": r.max_unobserved_entropy_bits,
                "wildcard_absorption_ratio": r.wildcard_absorption_ratio,
                "unused_active_vars": r.unused_active_vars,
                "nodes": r.nodes,
            })).collect::<Vec<_>>(),
            "nodes": self.nodes.iter().map(|n| json!({
                "node": n.node,
                "ambient": n.ambient,
                "location": n.location,
                "reachable_entry_states": n.reachable_entry_states,
                "visit_mass": n.visit_mass,
                "world_entropy_bits": n.world_entropy_bits,
                "unobserved_entropy_bits": n.unobserved_entropy_bits,
                "wildcard_absorption_ratio": n.wildcard_absorption_ratio,
                "unused_active_vars": n.unused_active_vars,
            })).collect::<Vec<_>>(),
            "sankey": {
                "mode": self.sankey.mode,
                "columns": self.sankey.columns,
                "nodes": self.sankey.nodes.iter().map(|n| json!({
                    "id": n.id,
                    "label": n.label,
                    "col": n.col,
                    "mass": n.mass,
                    "mdp_max": n.mdp_max,
                    "status": n.status,
                    "detail": n.detail,
                })).collect::<Vec<_>>(),
                "links": self.sankey.links.iter().map(|l| json!({
                    "source": l.source,
                    "target": l.target,
                    "value": l.value,
                    "mdp_max": l.mdp_max,
                    "status": l.status,
                    "label": l.label,
                })).collect::<Vec<_>>(),
            },
            "matrix": {
                "vars": self.matrix.vars,
                "var_domains": self.matrix.var_domains,
                "cartesian_total": self.matrix.cartesian_total,
                "cartesian_capped": self.matrix.cartesian_capped,
                "reachable_count": self.matrix.reachable_count,
                "specialized_count": self.matrix.specialized_count,
                "wildcard_count": self.matrix.wildcard_count,
                "unobserved_count": self.matrix.unobserved_count,
                "cells": self.matrix.cells.iter().map(|c| json!({
                    "tuple": c.tuple,
                    "reachable": c.reachable,
                    "state_count": c.state_count,
                    "policy_mass": c.policy_mass,
                    "policy_mass_lo": c.policy_mass_lo,
                    "policy_mass_hi": c.policy_mass_hi,
                    "mdp_max": c.mdp_max,
                    "badge": c.badge,
                    "witness_trace": c.witness_trace.iter().map(|s| json!({
                        "action": s.action,
                        "state_summary": s.state_summary,
                    })).collect::<Vec<_>>(),
                    "trace_replayed": c.trace_replayed,
                    "match_snippet": c.match_snippet,
                    "ambient_snippet": c.ambient_snippet,
                })).collect::<Vec<_>>(),
            },
            "tags": self.tags.iter().map(|t| json!({
                "name": t.name,
                "reachable_states": t.reachable_states,
                "dead": t.dead,
                "unreacted": t.unreacted,
                "policy_mass": t.policy_mass,
                "mdp_min": t.mdp_min,
                "mdp_max": t.mdp_max,
                "reacting_nodes": t.reacting_nodes,
            })).collect::<Vec<_>>(),
            "wildcard_tables": self.wildcard_tables.iter().map(|w| json!({
                "table_name": w.table_name,
                "node_title": w.node_title,
                "ambient": w.ambient,
                "total_reachable_tuples": w.total_reachable_tuples,
                "specialized_tuple_count": w.specialized_tuple_count,
                "wildcard_absorbed_count": w.wildcard_absorbed_count,
                "wildcard_pressure_ratio": w.wildcard_pressure_ratio,
                "wasted_entropy_bits": w.wasted_entropy_bits,
                "hit_mass": w.hit_mass,
            })).collect::<Vec<_>>(),
            "topology": self.topology.as_ref().and_then(|t| serde_json::to_value(t).ok()),
            "consequence_depth": serde_json::to_value(&self.consequence_depth).unwrap_or(JsonValue::Array(Vec::new())),
            "emit_collapse": serde_json::to_value(&self.emit_collapse).unwrap_or(JsonValue::Array(Vec::new())),
        })
    }
}

fn round6(v: f64) -> f64 {
    if !v.is_finite() {
        0.0
    } else {
        (v * 1_000_000.0).round() / 1_000_000.0
    }
}

fn classify_mass_status(policy_mass: f64, mdp_max: f64, is_wildcard: bool) -> &'static str {
    if mdp_max <= 0.0 && policy_mass <= 0.0 {
        "dead"
    } else if is_wildcard {
        "wildcard"
    } else if policy_mass < 0.01 {
        "rare"
    } else {
        "normal"
    }
}

fn scalar_var_domain(prog: &CompiledProgram, vid: u16) -> Option<Vec<(Value, String)>> {
    let ty = &prog.vars[vid as usize].ty;
    match ty {
        IrType::Bool => Some(vec![
            (Value::Bool(false), "false".into()),
            (Value::Bool(true), "true".into()),
        ]),
        IrType::Enum(eid) => Some(
            prog.enums[*eid as usize]
                .variants
                .iter()
                .enumerate()
                .map(|(i, name)| (Value::Enum(i as u16), name.clone()))
                .collect(),
        ),
        IrType::Region => Some(
            prog.regions
                .iter()
                .enumerate()
                .map(|(i, name)| (Value::Region(i as u16), name.clone()))
                .collect(),
        ),
        IrType::IntRange { lo, hi } => {
            let span = *hi as i128 - *lo as i128 + 1;
            if span > 0 && span <= 64 {
                Some((*lo..=*hi).map(|n| (Value::Int(n), n.to_string())).collect())
            } else {
                None
            }
        }
        _ => None,
    }
}

fn pick_matrix_vars(
    prog: &CompiledProgram,
    graph: &StateGraph,
    explicit_vars: Option<&[String]>,
) -> Result<Vec<u16>, String> {
    if let Some(names) = explicit_vars {
        let mut ids = Vec::new();
        for name in names {
            let v = prog
                .vars
                .iter()
                .find(|v| v.name == *name)
                .ok_or_else(|| format!("unknown state variable '{name}' in --vars"))?;
            if !ids.contains(&v.id) {
                ids.push(v.id);
            }
        }
        if ids.is_empty() {
            return Err("--vars must list at least one state variable".into());
        }
        if ids.len() > MAX_MATRIX_VARS {
            return Err(format!(
                "--vars supports at most {MAX_MATRIX_VARS} variables for the 2D/4D matrix grid (got {})",
                ids.len()
            ));
        }
        return Ok(ids);
    }

    // Auto-select up to 4 most informative varying scalar variables:
    // prioritize reaction-table scrutinee variables first, then other non-location varying scalars,
    // then location if needed.
    let mut table_vars = BitSet256::EMPTY;
    for tbl in &prog.reaction_tables {
        for e in &tbl.scrutinees {
            table_vars = table_vars.union(e.read_var_mask());
        }
    }

    let mut varying_scalars: Vec<(u8, u16)> = Vec::new();
    for (vid, v) in prog.vars.iter().enumerate() {
        let vid_u16 = vid as u16;
        let is_scalar = matches!(
            v.ty,
            IrType::Bool | IrType::Enum(_) | IrType::Region | IrType::IntRange { .. }
        );
        if !is_scalar {
            continue;
        }
        let mut first: Option<Value> = None;
        let mut varies = false;
        for st in &graph.states {
            let val = st.vars[vid];
            if let Some(f) = first {
                if val != f {
                    varies = true;
                    break;
                }
            } else {
                first = Some(val);
            }
        }
        if !varies {
            continue;
        }
        let prio = if table_vars.contains(vid as u32) && Some(vid_u16) != prog.loc_var_id {
            0
        } else if Some(vid_u16) != prog.loc_var_id {
            1
        } else {
            2
        };
        varying_scalars.push((prio, vid_u16));
    }
    varying_scalars.sort();
    let mut chosen: Vec<u16> = varying_scalars
        .into_iter()
        .take(MAX_MATRIX_VARS)
        .map(|(_, vid)| vid)
        .collect();

    if chosen.is_empty() {
        chosen = prog
            .vars
            .iter()
            .filter(|v| {
                matches!(
                    v.ty,
                    IrType::Bool | IrType::Enum(_) | IrType::Region | IrType::IntRange { .. }
                )
            })
            .take(MAX_MATRIX_VARS)
            .map(|v| v.id)
            .collect();
    }
    Ok(chosen)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CellReactionClass {
    Specialized,
    Wildcard,
    Unobserved,
}

fn eval_table_class_on_state(
    prog: &CompiledProgram,
    st: &WorldState,
    table: &IrReactionTable,
) -> Option<CellReactionClass> {
    let ctx = EvalCtx::new(prog, st);
    let mut raw = Vec::with_capacity(table.scrutinees.len());
    for e in &table.scrutinees {
        raw.push(eval_expr(e, ctx).ok()?);
    }
    for arm in &table.arms {
        let matched = arm
            .values
            .iter()
            .zip(raw.iter())
            .all(|(pat, v)| pat.is_none_or(|p| p == *v));
        if matched {
            let all_concrete = arm.values.iter().all(|v| v.is_some());
            return Some(if all_concrete {
                CellReactionClass::Specialized
            } else {
                CellReactionClass::Wildcard
            });
        }
    }
    if table.has_default {
        Some(CellReactionClass::Wildcard)
    } else {
        Some(CellReactionClass::Unobserved)
    }
}

fn state_can_trigger_node(prog: &CompiledProgram, st: &WorldState, nid: u16) -> bool {
    if let Some(d) = &st.dialogue {
        return d.node_id == nid;
    }
    let node = &prog.nodes[nid as usize];
    if let Some(loc) = node.location
        && current_region(prog, st) != Some(loc)
    {
        return false;
    }
    match node.requires_expr() {
        None => true,
        Some(req) => eval_bool(&req, EvalCtx::new(prog, st)).unwrap_or(false),
    }
}

fn build_match_snippet(var_names: &[String], tuple: &[String]) -> String {
    let pat = if tuple.len() == 1 {
        tuple[0].clone()
    } else {
        format!("({})", tuple.join(", "))
    };
    let desc: Vec<String> = var_names
        .iter()
        .zip(tuple.iter())
        .map(|(k, v)| format!("{k}={v}"))
        .collect();
    format!(
        "<<case {pat}>>\n    Speaker: \"Specialized reaction for {}.\"\n",
        desc.join(", ")
    )
}

fn build_ambient_snippet(
    prog: &CompiledProgram,
    cell_idx: usize,
    var_names: &[String],
    tuple: &[String],
    witness_region: Option<&str>,
) -> String {
    let mut conds = Vec::with_capacity(var_names.len());
    for (k, v) in var_names.iter().zip(tuple.iter()) {
        conds.push(format!("{k} == {v}"));
    }
    let req_expr = if conds.is_empty() {
        "true".to_string()
    } else {
        conds.join(" && ")
    };
    let loc_line = witness_region
        .or_else(|| prog.regions.first().map(|s| s.as_str()))
        .map(|r| format!("location: {r}\n"))
        .unwrap_or_default();
    let desc: Vec<String> = var_names
        .iter()
        .zip(tuple.iter())
        .map(|(k, v)| format!("{k}={v}"))
        .collect();
    format!(
        "title: AmbientReaction_{cell_idx}\n{loc_line}ambient: true\nrequires: {req_expr}\n---\nBystander: \"Reaction for {}.\"\n===\n",
        desc.join(", ")
    )
}

fn build_matrix_grid(
    prog: &CompiledProgram,
    graph: &StateGraph,
    mdp: &MdpModel,
    dtmc: &MdpModel,
    var_ids: &[u16],
    opts: &ProfilerOptions,
) -> Result<MatrixGridData, String> {
    let var_names: Vec<String> = var_ids
        .iter()
        .map(|&vid| prog.vars[vid as usize].name.clone())
        .collect();

    if var_ids.is_empty() {
        return Ok(MatrixGridData {
            vars: Vec::new(),
            var_domains: Vec::new(),
            cartesian_total: 0,
            cartesian_capped: false,
            reachable_count: 0,
            specialized_count: 0,
            wildcard_count: 0,
            unobserved_count: 0,
            cells: Vec::new(),
        });
    }

    // Group reachable states by formatted tuple.
    let mut tuple_states: BTreeMap<Vec<String>, Vec<usize>> = BTreeMap::new();
    for (sid, st) in graph.states.iter().enumerate() {
        if let Some(we) = &opts.when_expr
            && !eval_bool(we, EvalCtx::new(prog, st)).unwrap_or(false)
        {
            continue;
        }
        let tuple: Vec<String> = var_ids
            .iter()
            .map(|&vid| prog.format_value(&prog.vars[vid as usize].ty, st.vars[vid as usize]))
            .collect();
        tuple_states.entry(tuple).or_default().push(sid);
    }

    // Build ordered value domain per variable (static domain if small, else observed values).
    let mut var_domains: Vec<Vec<String>> = Vec::with_capacity(var_ids.len());
    let mut cartesian_total: u128 = 1;
    let mut domain_overflow = false;
    for (pos, &vid) in var_ids.iter().enumerate() {
        if let Some(dom) = scalar_var_domain(prog, vid) {
            let names: Vec<String> = dom.into_iter().map(|(_, s)| s).collect();
            cartesian_total = match cartesian_total.checked_mul(names.len() as u128) {
                Some(p) => p,
                None => {
                    domain_overflow = true;
                    u128::MAX
                }
            };
            var_domains.push(names);
        } else {
            let obs: BTreeSet<String> = tuple_states.keys().map(|t| t[pos].clone()).collect();
            let names: Vec<String> = obs.into_iter().collect();
            cartesian_total = cartesian_total.saturating_mul(names.len().max(1) as u128);
            domain_overflow = true;
            var_domains.push(names);
        }
    }

    let cartesian_capped = domain_overflow || cartesian_total > MAX_CARTESIAN_GRID_CELLS;

    // Identify reaction tables that observe at least one of the selected variables.
    let mut selected_mask = BitSet256::EMPTY;
    for &vid in var_ids {
        selected_mask.set(vid as u32);
    }
    let relevant_tables: Vec<&IrReactionTable> = prog
        .reaction_tables
        .iter()
        .filter(|t| {
            let mut m = BitSet256::EMPTY;
            for e in &t.scrutinees {
                m = m.union(e.read_var_mask());
            }
            !(m.intersect(selected_mask).is_empty())
        })
        .collect();

    // Enumerate cell tuples: full Cartesian product when <= 256 cells, else reachable cells only.
    let cell_tuples: Vec<Vec<String>> = if !cartesian_capped {
        let mut prod: Vec<Vec<String>> = vec![Vec::new()];
        for dom in &var_domains {
            let mut next = Vec::with_capacity(prod.len() * dom.len());
            for prefix in &prod {
                for val in dom {
                    let mut row = prefix.clone();
                    row.push(val.clone());
                    next.push(row);
                }
            }
            prod = next;
        }
        prod
    } else {
        tuple_states.keys().take(256).cloned().collect()
    };

    let mut cells = Vec::with_capacity(cell_tuples.len());
    let mut reachable_count = 0usize;
    let mut specialized_count = 0usize;
    let mut wildcard_count = 0usize;
    let mut unobserved_count = 0usize;

    for (cell_idx, tuple) in cell_tuples.into_iter().enumerate() {
        let match_snippet = build_match_snippet(&var_names, &tuple);
        if let Some(sids) = tuple_states.get(&tuple) {
            reachable_count += 1;
            let mut targets = vec![false; graph.states.len()];
            for &sid in sids {
                targets[sid] = true;
            }
            let p_iv = if !graph.states.is_empty() {
                let p_vals = dtmc.reach_prob_max(&targets, opts.epsilon, 100_000)?;
                dtmc.aggregate_init_avg(&p_vals)
            } else {
                ProbInterval::ZERO
            };
            let m_iv = if !graph.states.is_empty() {
                let m_vals = mdp.reach_prob_max(&targets, opts.epsilon, 100_000)?;
                mdp.aggregate_init_max(&m_vals)
            } else {
                ProbInterval::ZERO
            };

            let mut saw_spec = false;
            let mut saw_wc = false;
            for &sid in sids {
                let st = &graph.states[sid];
                for tbl in &relevant_tables {
                    if let Some(nid) = tbl.node_id
                        && !state_can_trigger_node(prog, st, nid)
                    {
                        continue;
                    }
                    match eval_table_class_on_state(prog, st, tbl) {
                        Some(CellReactionClass::Specialized) => saw_spec = true,
                        Some(CellReactionClass::Wildcard) => saw_wc = true,
                        _ => {}
                    }
                }
                if saw_spec {
                    break;
                }
            }
            let badge = if saw_spec {
                specialized_count += 1;
                "Specialized"
            } else if saw_wc {
                wildcard_count += 1;
                "Wildcard"
            } else {
                unobserved_count += 1;
                "Unobserved"
            };

            let first_sid = sids[0];
            let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, first_sid);
            let (witness_trace, trace_replayed) =
                graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
            let witness_region = current_region(prog, &graph.states[first_sid])
                .map(|r| prog.regions[r as usize].as_str());
            let ambient_snippet =
                build_ambient_snippet(prog, cell_idx, &var_names, &tuple, witness_region);

            cells.push(MatrixGridCell {
                tuple,
                reachable: true,
                state_count: sids.len(),
                policy_mass: round6(p_iv.mid()),
                policy_mass_lo: round6(p_iv.lo),
                policy_mass_hi: round6(p_iv.hi),
                mdp_max: round6(m_iv.mid()),
                badge: badge.into(),
                witness_trace,
                trace_replayed,
                match_snippet,
                ambient_snippet,
            });
        } else {
            let ambient_snippet = build_ambient_snippet(prog, cell_idx, &var_names, &tuple, None);
            cells.push(MatrixGridCell {
                tuple,
                reachable: false,
                state_count: 0,
                policy_mass: 0.0,
                policy_mass_lo: 0.0,
                policy_mass_hi: 0.0,
                mdp_max: 0.0,
                badge: "Unreachable".into(),
                witness_trace: Vec::new(),
                trace_replayed: false,
                match_snippet,
                ambient_snippet,
            });
        }
    }

    Ok(MatrixGridData {
        vars: var_names,
        var_domains,
        cartesian_total,
        cartesian_capped,
        reachable_count,
        specialized_count,
        wildcard_count,
        unobserved_count,
        cells,
    })
}

fn build_sankey(
    prog: &CompiledProgram,
    stats: &StatsReport,
    blindspots: &BlindspotReport,
    tags: &TagsReport,
    regions: &[RegionHeatmapRow],
    nodes_hm: &[NodeHeatmapRow],
) -> SankeyDiagram {
    let mut s_nodes: Vec<SankeyNode> = Vec::new();
    let mut s_links: Vec<SankeyLink> = Vec::new();

    let has_tables = !blindspots.wildcard_tables.is_empty();
    let has_choices = !stats.choice_impacts.is_empty();

    if has_tables || has_choices {
        // 4-column narrative flow: Choices -> Convergence / Tables -> Reaction Arms -> Outcomes / Tags
        let columns = vec![
            "Choices / Branches".into(),
            "Convergence / Tables".into(),
            "Reaction Arms".into(),
            "Outcomes / Tags".into(),
        ];

        // Column 0: Choice branches (from ChoiceImpactAudit) or Initial Root
        let mut col0_ids: Vec<(String, f64)> = Vec::new();
        if has_choices {
            for (ci, imp) in stats.choice_impacts.iter().enumerate() {
                let id_a = format!("c0_a_{ci}");
                let id_b = format!("c0_b_{ci}");
                let ma = round6(imp.branch_a_mass.mid());
                let mb = round6(imp.branch_b_mass.mid());
                s_nodes.push(SankeyNode {
                    id: id_a.clone(),
                    label: format!("{} (A)", imp.name),
                    col: 0,
                    mass: ma,
                    mdp_max: ma,
                    status: classify_mass_status(ma, ma, false).into(),
                    detail: format!(
                        "TV={:.3}, MI={:.3} bits",
                        imp.tv_distance, imp.mutual_info_bits
                    ),
                });
                s_nodes.push(SankeyNode {
                    id: id_b.clone(),
                    label: format!("{} (B)", imp.name),
                    col: 0,
                    mass: mb,
                    mdp_max: mb,
                    status: classify_mass_status(mb, mb, false).into(),
                    detail: format!(
                        "TV={:.3}, MI={:.3} bits",
                        imp.tv_distance, imp.mutual_info_bits
                    ),
                });
                col0_ids.push((id_a, ma));
                col0_ids.push((id_b, mb));
            }
        } else {
            s_nodes.push(SankeyNode {
                id: "c0_init".into(),
                label: "Playthrough Start".into(),
                col: 0,
                mass: 1.0,
                mdp_max: 1.0,
                status: "normal".into(),
                detail: format!("Policy: {}", stats.policy.as_str()),
            });
            col0_ids.push(("c0_init".into(), 1.0));
        }

        // Column 1: Reaction Tables (or Regions if no tables)
        let mut col1_ids: Vec<(String, String, f64)> = Vec::new();
        if has_tables {
            for (ti, tbl) in blindspots.wildcard_tables.iter().enumerate() {
                let id = format!("c1_t_{ti}");
                let m = round6(tbl.total_hit_mass.mid());
                let is_wc = tbl.wildcard_pressure_ratio >= 0.5;
                s_nodes.push(SankeyNode {
                    id: id.clone(),
                    label: tbl.table_name.clone(),
                    col: 1,
                    mass: m,
                    mdp_max: m,
                    status: classify_mass_status(m, m, is_wc).into(),
                    detail: format!(
                        "Wildcard pressure: {:.1}%, Wasted H(S|A): {:.2} bits",
                        tbl.wildcard_pressure_ratio * 100.0,
                        tbl.wasted_entropy_bits
                    ),
                });
                col1_ids.push((id, tbl.table_name.clone(), m));
            }
        } else {
            for (ri, r) in regions.iter().take(8).enumerate() {
                let id = format!("c1_r_{ri}");
                s_nodes.push(SankeyNode {
                    id: id.clone(),
                    label: r.region.clone(),
                    col: 1,
                    mass: r.visit_mass,
                    mdp_max: r.visit_mass,
                    status: classify_mass_status(r.visit_mass, r.visit_mass, false).into(),
                    detail: format!("{} states", r.reachable_states),
                });
                col1_ids.push((id, r.region.clone(), r.visit_mass));
            }
        }

        // Link Col 0 -> Col 1 proportionally by source share * target mass
        let col0_sum: f64 = col0_ids.iter().map(|(_, m)| *m).sum::<f64>().max(1e-9);
        for (src, sm) in &col0_ids {
            let share = (*sm / col0_sum).clamp(0.0, 1.0);
            for (dst, dst_lbl, tm) in &col1_ids {
                let v = round6(share * *tm);
                s_links.push(SankeyLink {
                    source: src.clone(),
                    target: dst.clone(),
                    value: v,
                    mdp_max: *tm,
                    status: classify_mass_status(v, *tm, false).into(),
                    label: format!("-> {dst_lbl}"),
                });
            }
        }

        // Column 2: Reaction Arms (from stats.match_arm_masses + default absorption)
        let mut col2_ids: Vec<(String, f64, f64, bool)> = Vec::new();
        for (ai, arm) in stats.match_arm_masses.iter().take(20).enumerate() {
            let id = format!("c2_arm_{ai}");
            let pm = round6(arm.policy_hit_prob.mid());
            let mm = round6(arm.mdp_max_hit_prob.mid());
            let is_wc = arm.pattern_label.contains('_')
                || arm.pattern_label.eq_ignore_ascii_case("default");
            let status = classify_mass_status(pm, mm, is_wc);
            s_nodes.push(SankeyNode {
                id: id.clone(),
                label: arm.pattern_label.clone(),
                col: 2,
                mass: pm,
                mdp_max: mm,
                status: status.into(),
                detail: format!(
                    "{} | policy={:.2}%, mdp_max={:.2}%",
                    arm.table_name,
                    pm * 100.0,
                    mm * 100.0
                ),
            });
            col2_ids.push((id.clone(), pm, mm, is_wc));

            if let Some((src_id, _, _)) = col1_ids.iter().find(|(_, name, _)| name == &arm.table_name)
                .or_else(|| col1_ids.first())
            {
                s_links.push(SankeyLink {
                    source: src_id.clone(),
                    target: id,
                    value: pm,
                    mdp_max: mm,
                    status: status.into(),
                    label: arm.pattern_label.clone(),
                });
            }
        }
        // Add explicit default-fallback nodes for tables with default absorption > 0
        for (ti, tbl) in blindspots.wildcard_tables.iter().enumerate() {
            let def_m = round6(tbl.default_absorbed_mass.mid());
            if tbl.default_absorbed_count > 0 || def_m > 0.0 {
                let id = format!("c2_def_{ti}");
                let status = classify_mass_status(def_m, def_m.max(0.01), true);
                s_nodes.push(SankeyNode {
                    id: id.clone(),
                    label: format!("{} :: <<default>>", tbl.table_name),
                    col: 2,
                    mass: def_m,
                    mdp_max: def_m,
                    status: status.into(),
                    detail: format!(
                        "Fallback absorbs {} tuple(s), {:.2}% policy mass",
                        tbl.default_absorbed_count,
                        def_m * 100.0
                    ),
                });
                col2_ids.push((id.clone(), def_m, def_m, true));
                let src_id = format!("c1_t_{ti}");
                s_links.push(SankeyLink {
                    source: src_id,
                    target: id,
                    value: def_m,
                    mdp_max: def_m,
                    status: status.into(),
                    label: "<<default>> fallback".into(),
                });
            }
        }
        if col2_ids.is_empty() {
            for (ni, n) in nodes_hm.iter().take(12).enumerate() {
                let id = format!("c2_n_{ni}");
                let status = classify_mass_status(n.visit_mass, n.visit_mass, n.wildcard_absorption_ratio >= 0.5);
                s_nodes.push(SankeyNode {
                    id: id.clone(),
                    label: n.node.clone(),
                    col: 2,
                    mass: n.visit_mass,
                    mdp_max: n.visit_mass,
                    status: status.into(),
                    detail: format!("H_unobs={:.2} bits", n.unobserved_entropy_bits),
                });
                col2_ids.push((id.clone(), n.visit_mass, n.visit_mass, false));
                if let Some((src_id, _, _)) = col1_ids.first() {
                    s_links.push(SankeyLink {
                        source: src_id.clone(),
                        target: id,
                        value: n.visit_mass,
                        mdp_max: n.visit_mass,
                        status: status.into(),
                        label: n.node.clone(),
                    });
                }
            }
        }

        // Column 3: Outcomes (from stats.outcome_masses) or Named Tags
        let mut col3_ids: Vec<(String, f64, f64)> = Vec::new();
        let mut sorted_outcomes = stats.outcome_masses.clone();
        sorted_outcomes.sort_by(|a, b| {
            b.policy_prob
                .mid()
                .total_cmp(&a.policy_prob.mid())
                .then_with(|| a.tuple.cmp(&b.tuple))
        });
        for (oi, om) in sorted_outcomes.iter().take(12).enumerate() {
            let id = format!("c3_o_{oi}");
            let pm = round6(om.policy_prob.mid());
            let mm = round6(om.mdp_max.mid());
            let lbl = if om.tuple.len() == 1 {
                om.tuple[0].clone()
            } else {
                format!("({})", om.tuple.join(", "))
            };
            s_nodes.push(SankeyNode {
                id: id.clone(),
                label: lbl,
                col: 3,
                mass: pm,
                mdp_max: mm,
                status: classify_mass_status(pm, mm, false).into(),
                detail: format!(
                    "policy={:.2}%, mdp=[{:.1}%, {:.1}%]",
                    pm * 100.0,
                    om.mdp_min.mid() * 100.0,
                    mm * 100.0
                ),
            });
            col3_ids.push((id, pm, mm));
        }
        if col3_ids.is_empty() && !tags.tags.is_empty() {
            for (ti, t) in tags.tags.iter().take(12).enumerate() {
                let id = format!("c3_tag_{ti}");
                let pm = round6(t.policy_prob.map(|p| p.mid()).unwrap_or(0.0));
                let mm = round6(t.mdp_max.map(|p| p.mid()).unwrap_or(0.0));
                s_nodes.push(SankeyNode {
                    id: id.clone(),
                    label: format!("tag {}", t.name),
                    col: 3,
                    mass: pm,
                    mdp_max: mm,
                    status: classify_mass_status(pm, mm, false).into(),
                    detail: format!("{} states, policy={:.2}%", t.reachable_states, pm * 100.0),
                });
                col3_ids.push((id, pm, mm));
            }
        }

        // Link Col 2 -> Col 3 proportionally (keeps ribbons visually clean and mass-conserving)
        let col2_sum: f64 = col2_ids.iter().map(|(_, m, _, _)| *m).sum::<f64>().max(1e-9);
        for (src, sm, _, is_wc) in &col2_ids {
            if *sm <= 0.0 {
                continue;
            }
            let share = (*sm / col2_sum).clamp(0.0, 1.0);
            for (dst, tm, tmm) in &col3_ids {
                let v = round6(share * *tm);
                if v > 0.0 || *tmm <= 0.0 {
                    s_links.push(SankeyLink {
                        source: src.clone(),
                        target: dst.clone(),
                        value: v,
                        mdp_max: *tmm,
                        status: classify_mass_status(v, *tmm, *is_wc).into(),
                        label: format!("{:.1}%", v * 100.0),
                    });
                }
            }
        }

        SankeyDiagram {
            mode: "choice_reaction".into(),
            columns,
            nodes: s_nodes,
            links: s_links,
        }
    } else {
        // Fallback topology-to-outcome alluvial flow for dialogue-free / table-free programs
        let columns = vec![
            "Start".into(),
            "Regions".into(),
            "Dialogue Nodes".into(),
            "Outcomes / Tags".into(),
        ];
        s_nodes.push(SankeyNode {
            id: "c0_start".into(),
            label: "Initial State".into(),
            col: 0,
            mass: 1.0,
            mdp_max: 1.0,
            status: "normal".into(),
            detail: format!("{} reachable states", stats.states_explored),
        });

        for (ri, r) in regions.iter().take(10).enumerate() {
            let id = format!("c1_r_{ri}");
            let st = classify_mass_status(r.visit_mass, r.visit_mass, false);
            s_nodes.push(SankeyNode {
                id: id.clone(),
                label: r.region.clone(),
                col: 1,
                mass: r.visit_mass,
                mdp_max: r.visit_mass,
                status: st.into(),
                detail: format!("{} states, {:.1}% hit", r.reachable_states, r.visit_mass * 100.0),
            });
            s_links.push(SankeyLink {
                source: "c0_start".into(),
                target: id,
                value: r.visit_mass,
                mdp_max: r.visit_mass,
                status: st.into(),
                label: r.region.clone(),
            });
        }

        for (ni, n) in nodes_hm.iter().take(12).enumerate() {
            let id = format!("c2_n_{ni}");
            let st = classify_mass_status(n.visit_mass, n.visit_mass, false);
            s_nodes.push(SankeyNode {
                id: id.clone(),
                label: n.node.clone(),
                col: 2,
                mass: n.visit_mass,
                mdp_max: n.visit_mass,
                status: st.into(),
                detail: format!(
                    "hit={:.1}%, H_unobs={:.2} bits",
                    n.visit_mass * 100.0,
                    n.unobserved_entropy_bits
                ),
            });
            let src_id = n
                .location
                .as_deref()
                .and_then(|loc| {
                    regions
                        .iter()
                        .position(|r| r.region == loc)
                        .map(|ri| format!("c1_r_{ri}"))
                })
                .unwrap_or_else(|| "c0_start".into());
            s_links.push(SankeyLink {
                source: src_id,
                target: id,
                value: n.visit_mass,
                mdp_max: n.visit_mass,
                status: st.into(),
                label: n.node.clone(),
            });
        }

        let mut sorted_outcomes = stats.outcome_masses.clone();
        sorted_outcomes.sort_by(|a, b| {
            b.policy_prob
                .mid()
                .total_cmp(&a.policy_prob.mid())
                .then_with(|| a.tuple.cmp(&b.tuple))
        });
        for (oi, om) in sorted_outcomes.iter().take(10).enumerate() {
            let id = format!("c3_o_{oi}");
            let pm = round6(om.policy_prob.mid());
            let mm = round6(om.mdp_max.mid());
            let st = classify_mass_status(pm, mm, false);
            let lbl = if om.tuple.len() == 1 {
                om.tuple[0].clone()
            } else {
                format!("({})", om.tuple.join(", "))
            };
            s_nodes.push(SankeyNode {
                id: id.clone(),
                label: lbl,
                col: 3,
                mass: pm,
                mdp_max: mm,
                status: st.into(),
                detail: format!("policy={:.2}%, mdp_max={:.2}%", pm * 100.0, mm * 100.0),
            });
            let link_src = if !nodes_hm.is_empty() {
                "c2_n_0".to_string()
            } else if !regions.is_empty() {
                "c1_r_0".to_string()
            } else {
                "c0_start".to_string()
            };
            s_links.push(SankeyLink {
                source: link_src,
                target: id,
                value: pm,
                mdp_max: mm,
                status: st.into(),
                label: format!("{:.1}%", pm * 100.0),
            });
        }

        let _ = prog; // keep signature uniform
        SankeyDiagram {
            mode: "topology_outcome".into(),
            columns,
            nodes: s_nodes,
            links: s_links,
        }
    }
}

/// Computes the complete `NarrativeProfile` for `jaquay graph --format html`.
pub fn build_narrative_profile(
    prog: &CompiledProgram,
    check_report: &CheckReport,
    opts: &ProfilerOptions,
) -> Result<NarrativeProfile, String> {
    let stats_cfg = StatsConfig {
        max_states: opts.max_states,
        epsilon: opts.epsilon,
        max_iters: 100_000,
        policy: opts.policy,
    };
    let scope_label = opts.when_display.as_deref().unwrap_or("when");
    let scope_arg = opts.when_expr.as_ref().map(|e| (scope_label, e));

    let stats_rep = analyze_program_stats(prog, stats_cfg, None, scope_arg, &[])?;
    let blindspots_rep = audit_blindspots(
        prog,
        BlindspotConfig {
            max_states: opts.max_states,
            epsilon: opts.epsilon,
            max_iters: 100_000,
            policy: opts.policy,
            top_k: 8,
            ..BlindspotConfig::default()
        },
        scope_arg,
        None,
    )?;
    let tags_rep = audit_tags(
        prog,
        TagsConfig {
            max_states: opts.max_states,
            epsilon: opts.epsilon,
            max_iters: 100_000,
            policy: opts.policy,
        },
    )?;

    // Build exact StateGraph (no symmetry so per-region and per-cell projections are concrete)
    let graph = StateGraph::explore_with_options(
        prog,
        CheckOptions {
            max_states: opts.max_states,
            use_symmetry: false,
            use_por: false,
        },
    );
    let mdp = MdpModel::from_graph(prog, &graph);
    let dtmc = mdp.induce_dtmc(opts.policy);

    // Map node_title -> max wildcard_pressure_ratio from wildcard_tables
    let mut node_wc_pressure: BTreeMap<String, f64> = BTreeMap::new();
    for tbl in &blindspots_rep.wildcard_tables {
        if let Some(nt) = &tbl.node_title {
            let e = node_wc_pressure.entry(nt.clone()).or_insert(0.0);
            if tbl.wildcard_pressure_ratio > *e {
                *e = tbl.wildcard_pressure_ratio;
            }
        }
    }

    // Build per-node heatmap rows
    let mut node_rows = Vec::with_capacity(blindspots_rep.node_blindspots.len());
    for nb in &blindspots_rep.node_blindspots {
        let wc = node_wc_pressure.get(&nb.node).copied().unwrap_or(0.0);
        node_rows.push(NodeHeatmapRow {
            node: nb.node.clone(),
            ambient: nb.ambient,
            location: nb.location.clone(),
            reachable_entry_states: nb.reachable_entry_states,
            visit_mass: round6(nb.entry_hit_mass.mid()),
            world_entropy_bits: round6(nb.world_entropy_bits),
            unobserved_entropy_bits: round6(nb.unobserved_entropy_bits),
            wildcard_absorption_ratio: round6(wc),
            unused_active_vars: nb
                .unused_active_vars
                .iter()
                .map(|u| format!("{} ({} vals)", u.var_name, u.distinct_values))
                .collect(),
        });
    }

    // Build per-region heatmap rows with exact SIVI visit mass P_policy(<> at(R))
    let mut region_rows = Vec::with_capacity(prog.regions.len());
    let rb_by_name: BTreeMap<&str, _> = blindspots_rep
        .region_blindspots
        .iter()
        .map(|rb| (rb.region.as_str(), rb))
        .collect();
    for (rid, rname) in prog.regions.iter().enumerate() {
        let mut targets = vec![false; graph.states.len()];
        let mut count = 0usize;
        for (sid, st) in graph.states.iter().enumerate() {
            if current_region(prog, st) == Some(rid as u16) {
                targets[sid] = true;
                count += 1;
            }
        }
        let visit_iv = if !graph.states.is_empty() && count > 0 {
            let vals = dtmc.reach_prob_max(&targets, opts.epsilon, 100_000)?;
            dtmc.aggregate_init_avg(&vals)
        } else {
            ProbInterval::ZERO
        };

        let rb = rb_by_name.get(rname.as_str());
        let active = rb.map(|x| x.active_var_count).unwrap_or(0);
        let observed = rb.map(|x| x.observed_active_var_count).unwrap_or(0);
        let unused_vars: Vec<String> = rb
            .map(|x| {
                x.unused_active_vars
                    .iter()
                    .map(|u| format!("{} ({} vals)", u.var_name, u.distinct_values))
                    .collect()
            })
            .unwrap_or_default();
        let unobs_ratio = if active > 0 {
            (active.saturating_sub(observed)) as f64 / active as f64
        } else {
            0.0
        };

        let bound_nodes: Vec<&NodeHeatmapRow> = node_rows
            .iter()
            .filter(|n| n.location.as_deref() == Some(rname.as_str()))
            .collect();
        let max_unobs_h = bound_nodes
            .iter()
            .map(|n| n.unobserved_entropy_bits)
            .fold(0.0f64, f64::max);
        let max_wc = bound_nodes
            .iter()
            .map(|n| n.wildcard_absorption_ratio)
            .fold(0.0f64, f64::max);

        region_rows.push(RegionHeatmapRow {
            region: rname.clone(),
            reachable_states: count,
            visit_mass: round6(visit_iv.mid()),
            visit_mass_lo: round6(visit_iv.lo),
            visit_mass_hi: round6(visit_iv.hi),
            active_var_count: active,
            observed_active_var_count: observed,
            unobserved_var_ratio: round6(unobs_ratio),
            max_unobserved_entropy_bits: round6(max_unobs_h),
            wildcard_absorption_ratio: round6(max_wc),
            unused_active_vars: unused_vars,
            nodes: bound_nodes.iter().map(|n| n.node.clone()).collect(),
        });
    }

    let matrix_var_ids = pick_matrix_vars(prog, &graph, opts.vars.as_deref())?;
    let matrix = build_matrix_grid(prog, &graph, &mdp, &dtmc, &matrix_var_ids, opts)?;

    let sankey = build_sankey(
        prog,
        &stats_rep,
        &blindspots_rep,
        &tags_rep,
        &region_rows,
        &node_rows,
    );

    let tags: Vec<TagProfileRow> = tags_rep
        .tags
        .iter()
        .map(|t| TagProfileRow {
            name: t.name.clone(),
            reachable_states: t.reachable_states,
            dead: t.dead,
            unreacted: t.zero_reactions,
            policy_mass: round6(t.policy_prob.map(|p| p.mid()).unwrap_or(0.0)),
            mdp_min: round6(t.mdp_min.map(|p| p.mid()).unwrap_or(0.0)),
            mdp_max: round6(t.mdp_max.map(|p| p.mid()).unwrap_or(0.0)),
            reacting_nodes: t.reacting_nodes.iter().map(|r| r.node.clone()).collect(),
        })
        .collect();

    let wildcard_tables: Vec<WildcardTableRow> = blindspots_rep
        .wildcard_tables
        .iter()
        .map(|t| WildcardTableRow {
            table_name: t.table_name.clone(),
            node_title: t.node_title.clone(),
            ambient: t.ambient,
            total_reachable_tuples: t.total_reachable_tuples,
            specialized_tuple_count: t.specialized_tuple_count,
            wildcard_absorbed_count: t.wildcard_absorbed_count,
            wildcard_pressure_ratio: round6(t.wildcard_pressure_ratio),
            wasted_entropy_bits: round6(t.wasted_entropy_bits),
            hit_mass: round6(t.total_hit_mass.mid()),
        })
        .collect();

    let truncated = check_report.truncated
        || graph.truncated
        || stats_rep.truncated
        || blindspots_rep.truncated
        || tags_rep.truncated;

    let topology = if !prog.regions.is_empty() {
        lint_navmap_topology_on_graph(prog, &graph, None).ok()
    } else {
        None
    };

    Ok(NarrativeProfile {
        policy: opts.policy.as_str().into(),
        truncated,
        states_explored: graph.states.len(),
        regions: region_rows,
        nodes: node_rows,
        sankey,
        matrix,
        tags,
        wildcard_tables,
        topology,
        consequence_depth: blindspots_rep.consequence_depth,
        emit_collapse: blindspots_rep.emit_collapse,
    })
}
