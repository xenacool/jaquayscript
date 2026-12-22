//! Reachability-filtered combinatorial reaction matrix (`jaquay matrix`, Issue #7).
//!
//! Projects the reachable state space (explicit BFS `StateGraph` or symbolic ROBBD via
//! existential quantification `∃ other_vars. (R ∧ scope)`) onto a user-selected tuple of state
//! variables `(v1, v2, ..., vk)`, returning every reachable combination alongside a shortest
//! `jaquay_ir::replay_trace`-verified witness playtrace.

use crate::bdd::project_reachable_tuples_symbolic;
use crate::{CheckConfig, CheckOptions, StateGraph, SymbolicConfig};
use jaquay_ir::{CompiledProgram, EvalCtx, IrExpr, eval_bool, eval_bool_with_nav, expr_uses_nav, open_nav_adjacency};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

pub use crate::shared::MatrixEntry;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReactionMatrixReport {
    pub backend: String,
    pub vars: Vec<String>,
    pub scope_node: Option<String>,
    pub scope_when: Option<String>,
    /// Total static Cartesian product size across the selected variables (`None` if non-scalar/overflow).
    pub cartesian_total: Option<u128>,
    pub reachable_count: usize,
    pub truncated: bool,
    pub entries: Vec<MatrixEntry>,
}

fn resolve_var_ids(prog: &CompiledProgram, var_names: &[String]) -> Result<Vec<u16>, String> {
    if var_names.is_empty() {
        return Err("`matrix` requires at least one variable in `--vars`".into());
    }
    let mut ids = Vec::with_capacity(var_names.len());
    for name in var_names {
        let var = prog
            .vars
            .iter()
            .find(|v| v.name == *name)
            .ok_or_else(|| format!("unknown state variable '{name}'"))?;
        ids.push(var.id);
    }
    Ok(ids)
}

fn resolve_node_id(prog: &CompiledProgram, at_node: Option<&str>) -> Result<Option<u16>, String> {
    match at_node {
        None => Ok(None),
        Some(title) => prog
            .nodes
            .iter()
            .find(|n| n.title == title)
            .map(|n| Some(n.id))
            .ok_or_else(|| format!("unknown dialogue node '{title}'")),
    }
}

fn cartesian_size(prog: &CompiledProgram, var_ids: &[u16]) -> Option<u128> {
    let mut total: u128 = 1;
    for &vid in var_ids {
        let dom = prog.domain_size(&prog.vars[vid as usize].ty)?;
        total = total.checked_mul(dom)?;
    }
    Some(total)
}

fn state_in_node_scope(prog: &CompiledProgram, state: &jaquay_ir::WorldState, nid: u16) -> bool {
    if let Some(d) = &state.dialogue {
        return d.node_id == nid;
    }
    let node = &prog.nodes[nid as usize];
    let Some(loc_r) = node.location else {
        return false;
    };
    if jaquay_ir::current_region(prog, state) != Some(loc_r) {
        return false;
    }
    match node.requires_expr() {
        None => true,
        Some(req) => eval_bool(&req, EvalCtx::new(prog, state)).unwrap_or(false),
    }
}

/// Computes the reachability-filtered combinatorial reaction matrix via explicit BFS.
pub fn compute_reaction_matrix_explicit(
    prog: &CompiledProgram,
    var_names: &[String],
    at_node: Option<&str>,
    when_expr: Option<&IrExpr>,
    when_display: Option<String>,
    cfg: CheckConfig,
) -> Result<ReactionMatrixReport, String> {
    let var_ids = resolve_var_ids(prog, var_names)?;
    let node_id = resolve_node_id(prog, at_node)?;
    let cartesian_total = cartesian_size(prog, &var_ids);

    // Disable symmetry reduction so concrete per-variable projections remain exact.
    let opts = CheckOptions {
        max_states: cfg.max_states,
        use_symmetry: false,
        use_por: false,
    };
    let (graph, _) = StateGraph::explore_with_options_inner(prog, prog.initial_states(), opts);
    let when_uses_nav = when_expr.is_some_and(expr_uses_nav);

    // BFS order guarantees the first state seen for each tuple has minimum transition depth.
    let mut seen: BTreeMap<Vec<String>, usize> = BTreeMap::new();
    for (sid, st) in graph.states.iter().enumerate() {
        if let Some(nid) = node_id
            && !state_in_node_scope(prog, st, nid)
        {
            continue;
        }
        if let Some(we) = when_expr {
            let ok = if when_uses_nav {
                let adj = open_nav_adjacency(prog, st).ok();
                eval_bool_with_nav(we, EvalCtx::new(prog, st), adj.as_deref()).unwrap_or(false)
            } else {
                eval_bool(we, EvalCtx::new(prog, st)).unwrap_or(false)
            };
            if !ok {
                continue;
            }
        }
        let tuple: Vec<String> = var_ids
            .iter()
            .map(|&vid| prog.format_value(&prog.vars[vid as usize].ty, st.vars[vid as usize]))
            .collect();
        seen.entry(tuple).or_insert(sid);
    }

    let mut entries = Vec::with_capacity(seen.len());
    for (tuple, sid) in seen {
        let (root_sid, labels) = graph.trace_root_and_labels_concrete(prog, sid);
        let (trace, replayed) =
            graph.format_and_verify_trace_from(prog, &graph.states[root_sid], &labels, false);
        entries.push(MatrixEntry {
            tuple,
            trace,
            trace_replayed: replayed,
        });
    }

    Ok(ReactionMatrixReport {
        backend: "explicit".into(),
        vars: var_names.to_vec(),
        scope_node: at_node.map(str::to_string),
        scope_when: when_display,
        cartesian_total,
        reachable_count: entries.len(),
        truncated: graph.truncated,
        entries,
    })
}

/// Computes the reachability-filtered combinatorial reaction matrix via symbolic ROBBD existential
/// projection (`∃ other_vars. (R ∧ scope)`).
pub fn compute_reaction_matrix_symbolic(
    prog: &CompiledProgram,
    var_names: &[String],
    at_node: Option<&str>,
    when_expr: Option<&IrExpr>,
    when_display: Option<String>,
    cfg: SymbolicConfig,
) -> Result<ReactionMatrixReport, String> {
    let var_ids = resolve_var_ids(prog, var_names)?;
    let node_id = resolve_node_id(prog, at_node)?;
    let cartesian_total = cartesian_size(prog, &var_ids);

    let (raw, truncated) = project_reachable_tuples_symbolic(
        prog,
        &var_ids,
        node_id,
        when_expr,
        cfg,
        10_000,
    )
    .map_err(|e| e.to_string())?;

    let entries: Vec<MatrixEntry> = raw
        .into_iter()
        .map(|(tuple, trace, trace_replayed)| MatrixEntry {
            tuple,
            trace,
            trace_replayed,
        })
        .collect();

    Ok(ReactionMatrixReport {
        backend: "symbolic-robbd".into(),
        vars: var_names.to_vec(),
        scope_node: at_node.map(str::to_string),
        scope_when: when_display,
        cartesian_total,
        reachable_count: entries.len(),
        truncated,
        entries,
    })
}
