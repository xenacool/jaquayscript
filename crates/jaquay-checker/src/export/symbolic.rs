//! Symbolic ROBBD disjoint cube and reaction-quotient exports (`jaquay export`).

use crate::bdd::layout::*;
use crate::bdd::model::*;
use crate::bdd::{Bdd, FALSE, SymbolicConfig, SymbolicError, TRUE};
use jaquay_ir::{CompiledProgram, IrExpr};
use std::collections::{BTreeMap, HashSet};

// ---------------------------------------------------------------------------
// Symbolic ROBBD Disjoint Cube & Reaction-Quotient Export (Issue #17)
// ---------------------------------------------------------------------------

fn build_node_match_bdd(model: &mut SymbolicModel<'_>, nid: u16) -> Result<Bdd, SymbolicError> {
    let node = &model.prog.nodes[nid as usize];
    let not_in = model.not_in_dialogue_bdd()?;
    if node.ambient {
        let mut g = not_in;
        if let Some(loc_r) = node.location {
            let at_loc = model.eval_state_pred(&IrExpr::At(loc_r))?;
            g = model.mgr.and(g, at_loc)?;
        }
        if let Some(req) = node.requires_expr() {
            let rb = model.eval_state_pred(&req)?;
            g = model.mgr.and(g, rb)?;
        }
        return Ok(g);
    }
    let at_n = model.eval_state_pred(&IrExpr::AtNode(nid))?;
    let mut enter_n = FALSE;
    if let Some(loc_r) = node.location {
        let at_loc = model.eval_state_pred(&IrExpr::At(loc_r))?;
        let mut g = model.mgr.and(not_in, at_loc)?;
        if let Some(req) = node.requires_expr() {
            let rb = model.eval_state_pred(&req)?;
            g = model.mgr.and(g, rb)?;
        }
        enter_n = g;
    }
    model.mgr.or(at_n, enter_n)
}

fn var_varies_in_bdd(
    model: &mut SymbolicModel<'_>,
    scope: Bdd,
    vid: u16,
) -> Result<bool, SymbolicError> {
    if scope == FALSE {
        return Ok(false);
    }
    let Some(sat) = model.mgr.sat_one(scope) else {
        return Ok(false);
    };
    let mut bit_vals = vec![false; model.num_state_bits];
    for (bdd_var, val) in sat {
        if bdd_var & 1 == 0 {
            let idx = (bdd_var / 2) as usize;
            if idx < bit_vals.len() {
                bit_vals[idx] = val;
            }
        }
    }
    let slot = model.slots[vid as usize].clone();
    let v0 = decode_slot(model.prog, &slot, &bit_vals);
    let eq0 = model.encode_slot_const(&slot, v0, false)?;
    let neq0 = model.mgr.not(eq0)?;
    let diff = model.mgr.and(scope, neq0)?;
    Ok(diff != FALSE)
}

struct SymbolicCubeLeaf {
    constraints: Vec<super::CubeConstraint>,
    tuple_count: u128,
    cube_bdd: Bdd,
}

#[allow(clippy::too_many_arguments)]
fn extract_bdd_cubes_rec(
    model: &mut SymbolicModel<'_>,
    proj: Bdd,
    var_ids: &[u16],
    vid_cubes: &[usize],
    static_doms: &[Option<Vec<jaquay_ir::Value>>],
    level: usize,
    cur_constraints: &mut Vec<super::CubeConstraint>,
    cur_cube_bdd: Bdd,
    max_cubes: usize,
    truncated: &mut bool,
    out: &mut Vec<SymbolicCubeLeaf>,
) -> Result<(), SymbolicError> {
    if proj == FALSE {
        return Ok(());
    }
    if level == var_ids.len() {
        if out.len() >= max_cubes {
            *truncated = true;
            return Ok(());
        }
        let mut tuple_count = 1u128;
        for (i, c) in cur_constraints.iter().enumerate() {
            let vid = var_ids[i];
            let dom_sz = static_doms[i]
                .as_ref()
                .map(|d| d.len() as u128)
                .or_else(|| model.prog.domain_size(&model.prog.vars[vid as usize].ty));
            tuple_count = tuple_count.saturating_mul(c.tuple_cardinality(dom_sz));
        }
        out.push(SymbolicCubeLeaf {
            constraints: cur_constraints.clone(),
            tuple_count,
            cube_bdd: cur_cube_bdd,
        });
        return Ok(());
    }

    let vid = var_ids[level];
    let slot = model.slots[vid as usize].clone();
    let ty = model.prog.vars[vid as usize].ty.clone();
    let vid_cube = vid_cubes[level];

    let mut group_order: Vec<Bdd> = Vec::new();
    let mut group_entries: std::collections::HashMap<Bdd, Vec<(jaquay_ir::Value, Bdd)>> =
        std::collections::HashMap::new();

    if let Some(dom) = &static_doms[level] {
        for &val in dom {
            let eq_val = model.encode_slot_const(&slot, val, false)?;
            let sub = model.mgr.and(proj, eq_val)?;
            if sub == FALSE {
                continue;
            }
            let residual = model.mgr.exists(sub, vid_cube)?;
            if !group_entries.contains_key(&residual) {
                group_order.push(residual);
            }
            group_entries
                .entry(residual)
                .or_default()
                .push((val, eq_val));
        }
    } else {
        // Non-scalar or large-range domain: enumerate reachable values via sat_one, never emit `*`.
        let mut rem = proj;
        let mut raw_vals: Vec<(String, jaquay_ir::Value, Bdd, Bdd)> = Vec::new();
        while rem != FALSE {
            if raw_vals.len() >= max_cubes {
                *truncated = true;
                break;
            }
            let Some(sat) = model.mgr.sat_one(rem) else {
                break;
            };
            let mut bit_vals = vec![false; model.num_state_bits];
            for (bdd_var, val) in sat {
                if bdd_var & 1 == 0 {
                    let idx = (bdd_var / 2) as usize;
                    if idx < bit_vals.len() {
                        bit_vals[idx] = val;
                    }
                }
            }
            let val = decode_slot(model.prog, &slot, &bit_vals);
            let eq_val = model.encode_slot_const(&slot, val, false)?;
            let sub = model.mgr.and(proj, eq_val)?;
            let residual = model.mgr.exists(sub, vid_cube)?;
            let fmt = model.prog.format_value(&ty, val);
            raw_vals.push((fmt, val, eq_val, residual));
            let neq = model.mgr.not(eq_val)?;
            rem = model.mgr.and(rem, neq)?;
        }
        raw_vals.sort_by(|a, b| a.0.cmp(&b.0));
        for (_, val, eq_val, residual) in raw_vals {
            if !group_entries.contains_key(&residual) {
                group_order.push(residual);
            }
            group_entries
                .entry(residual)
                .or_default()
                .push((val, eq_val));
        }
    }

    for residual in group_order {
        if out.len() >= max_cubes {
            *truncated = true;
            return Ok(());
        }
        let entries = &group_entries[&residual];
        let vals: Vec<jaquay_ir::Value> = entries.iter().map(|(v, _)| *v).collect();
        let constraint = super::build_cube_constraint(
            model.prog,
            &ty,
            static_doms[level].as_deref(),
            &vals,
        );
        let group_bdd = if matches!(constraint, super::CubeConstraint::Wildcard) {
            TRUE
        } else {
            let mut acc = FALSE;
            for &(_, eq_val) in entries {
                acc = model.mgr.or(acc, eq_val)?;
            }
            acc
        };
        let next_cube_bdd = model.mgr.and(cur_cube_bdd, group_bdd)?;
        cur_constraints.push(constraint);
        extract_bdd_cubes_rec(
            model,
            residual,
            var_ids,
            vid_cubes,
            static_doms,
            level + 1,
            cur_constraints,
            next_cube_bdd,
            max_cubes,
            truncated,
            out,
        )?;
        cur_constraints.pop();
    }
    Ok(())
}

fn project_and_extract_bdd_cubes(
    model: &mut SymbolicModel<'_>,
    scope: Bdd,
    var_ids: &[u16],
    max_cubes: usize,
) -> Result<(Vec<SymbolicCubeLeaf>, bool), SymbolicError> {
    if scope == FALSE {
        return Ok((Vec::new(), false));
    }
    let mut selected_set: HashSet<u32> = HashSet::new();
    let mut vid_cubes = Vec::with_capacity(var_ids.len());
    for &vid in var_ids {
        let mut vbits = Vec::new();
        model.slots[vid as usize].collect_bits(&mut vbits);
        let curr_vars: Vec<u32> = vbits.iter().map(|&b| b * 2).collect();
        for b in vbits {
            selected_set.insert(b);
        }
        vid_cubes.push(model.mgr.register_cube(&curr_vars));
    }
    let other_curr_vars: Vec<u32> = (0..model.num_state_bits as u32)
        .filter(|b| !selected_set.contains(b))
        .map(|b| b * 2)
        .collect();
    let other_cube = model.mgr.register_cube(&other_curr_vars);
    let proj = model.mgr.exists(scope, other_cube)?;

    let static_doms: Vec<Option<Vec<jaquay_ir::Value>>> = var_ids
        .iter()
        .map(|&vid| super::var_static_domain(model.prog, vid))
        .collect();

    let mut cur_constraints = Vec::with_capacity(var_ids.len());
    let mut leaves = Vec::new();
    let mut truncated = false;
    extract_bdd_cubes_rec(
        model,
        proj,
        var_ids,
        &vid_cubes,
        &static_doms,
        0,
        &mut cur_constraints,
        TRUE,
        max_cubes,
        &mut truncated,
        &mut leaves,
    )?;
    Ok((leaves, truncated))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn export_cubes_symbolic_inner(
    prog: &CompiledProgram,
    explicit_var_ids: Option<&[u16]>,
    node_id: Option<u16>,
    at_node_label: Option<&str>,
    when_expr: Option<&IrExpr>,
    when_display: Option<String>,
    cfg: SymbolicConfig,
    max_cubes: usize,
    include_witnesses: bool,
) -> Result<super::CubeExportReport, SymbolicError> {
    let mut model = SymbolicModel::build(prog, cfg)?;
    let (reached, layers) = model.compute_reachable()?;

    let mut scope = reached;
    if let Some(nid) = node_id {
        let node_scope = build_node_match_bdd(&mut model, nid)?;
        scope = model.mgr.and(scope, node_scope)?;
    }
    if let Some(we) = when_expr {
        let wb = model.eval_state_pred(we)?;
        scope = model.mgr.and(scope, wb)?;
    }

    let var_ids: Vec<u16> = match explicit_var_ids {
        Some(ids) => ids.to_vec(),
        None => {
            let mut varying = jaquay_ir::BitSet256::EMPTY;
            for vid in 0..prog.vars.len() {
                if var_varies_in_bdd(&mut model, scope, vid as u16)? {
                    varying.set(vid as u32);
                }
            }
            super::default_projection_vars(prog, varying)
        }
    };
    let resolved_var_names: Vec<String> = var_ids
        .iter()
        .map(|&vid| prog.vars[vid as usize].name.clone())
        .collect();
    let cartesian_total = super::cartesian_size(prog, &var_ids);

    let (approx_total, exact_total) = model.mgr.sat_count_curr(scope, model.num_state_bits);
    let total_scoped_states = exact_total.unwrap_or(approx_total as u128);

    let (leaves, truncated) = project_and_extract_bdd_cubes(&mut model, scope, &var_ids, max_cubes)?;

    let mut total_projected_tuples = 0u128;
    let mut cubes = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        let label = super::format_cube_label(&resolved_var_names, &leaf.constraints);
        let assignments: BTreeMap<String, String> = resolved_var_names
            .iter()
            .zip(leaf.constraints.iter())
            .map(|(n, c)| (n.clone(), c.format_value()))
            .collect();
        let in_cube = model.mgr.and(scope, leaf.cube_bdd)?;
        let (approx_c, exact_c) = model.mgr.sat_count_curr(in_cube, model.num_state_bits);
        let state_count = exact_c.unwrap_or(approx_c as u128);
        let (witness_trace, trace_replayed) = if include_witnesses && in_cube != FALSE {
            let (root_opt, _, labels) = model.extract_trace_to(&layers, in_cube)?;
            model.format_and_verify_trace(root_opt.as_ref(), &labels, false)
        } else {
            (Vec::new(), true)
        };
        total_projected_tuples = total_projected_tuples.saturating_add(leaf.tuple_count);
        cubes.push(super::DisjointCube {
            label,
            constraints: leaf.constraints,
            assignments,
            tuple_count: leaf.tuple_count,
            state_count,
            policy_mass: None,
            witness_trace,
            trace_replayed,
        });
    }

    let cube_count = cubes.len();
    let compression_ratio = if cube_count > 0 {
        total_projected_tuples as f64 / cube_count as f64
    } else {
        1.0
    };

    Ok(super::CubeExportReport {
        backend: "symbolic-robbd".into(),
        vars: resolved_var_names,
        scope_node: at_node_label.map(str::to_string),
        scope_when: when_display,
        truncated,
        total_scoped_states,
        total_projected_tuples,
        cartesian_total,
        cube_count,
        compression_ratio,
        cubes,
    })
}

struct SymbolicTableArmBdds {
    table_id: u16,
    node_id: Option<u16>,
    /// `(outcome_tag, is_wildcard, exact_first_match_bdd)`
    arms: Vec<(u16, bool, Bdd)>,
}

fn build_symbolic_table_arms(
    model: &mut SymbolicModel<'_>,
) -> Result<Vec<SymbolicTableArmBdds>, SymbolicError> {
    let mut out = Vec::new();
    for tid in 0..model.prog.reaction_tables.len() {
        let table = model.prog.reaction_tables[tid].clone();
        if !super::table_is_state_pure(&table) {
            continue;
        }
        let mut prior_matched = FALSE;
        let mut arms = Vec::new();
        for (idx, arm) in table.arms.iter().enumerate() {
            let cond_b = model.eval_state_pred(&arm.cond)?;
            let not_prior = model.mgr.not(prior_matched)?;
            let first_hit = model.mgr.and(cond_b, not_prior)?;
            prior_matched = model.mgr.or(prior_matched, cond_b)?;
            let is_wc = arm.values.iter().any(|v| v.is_none());
            arms.push((idx as u16, is_wc, first_hit));
        }
        let remainder = model.mgr.not(prior_matched)?;
        if table.has_default {
            arms.push((u16::MAX - 1, true, remainder));
        } else {
            arms.push((u16::MAX, false, remainder));
        }
        out.push(SymbolicTableArmBdds {
            table_id: table.id,
            node_id: table.node_id,
            arms,
        });
    }
    Ok(out)
}

#[allow(clippy::too_many_arguments)]
fn split_by_nodes_rec(
    model: &mut SymbolicModel<'_>,
    cur: Bdd,
    node_bdds: &[Bdd],
    idx: usize,
    matching: &mut Vec<u16>,
    max_classes: usize,
    truncated: &mut bool,
    out: &mut Vec<(Vec<u16>, Bdd)>,
) -> Result<(), SymbolicError> {
    if cur == FALSE {
        return Ok(());
    }
    if idx == node_bdds.len() {
        if out.len() >= max_classes {
            *truncated = true;
            return Ok(());
        }
        out.push((matching.clone(), cur));
        return Ok(());
    }
    let nb = node_bdds[idx];
    let not_nb = model.mgr.not(nb)?;
    let without_n = model.mgr.and(cur, not_nb)?;
    if without_n != FALSE {
        split_by_nodes_rec(
            model,
            without_n,
            node_bdds,
            idx + 1,
            matching,
            max_classes,
            truncated,
            out,
        )?;
    }
    if out.len() >= max_classes {
        *truncated = true;
        return Ok(());
    }
    let with_n = model.mgr.and(cur, nb)?;
    if with_n != FALSE {
        matching.push(idx as u16);
        split_by_nodes_rec(
            model,
            with_n,
            node_bdds,
            idx + 1,
            matching,
            max_classes,
            truncated,
            out,
        )?;
        matching.pop();
    }
    Ok(())
}

type GuardPartitionEntry = (Vec<(u16, u16, bool)>, Bdd);
type TablePartitionEntry = (Vec<(u16, u16)>, bool, Bdd);

#[allow(clippy::too_many_arguments)]
fn split_by_guards_rec(
    model: &mut SymbolicModel<'_>,
    cur: Bdd,
    guards: &[(u16, u16, Bdd)],
    idx: usize,
    acc: &mut Vec<(u16, u16, bool)>,
    max_classes: usize,
    truncated: &mut bool,
    out: &mut Vec<GuardPartitionEntry>,
) -> Result<(), SymbolicError> {
    if cur == FALSE {
        return Ok(());
    }
    if idx == guards.len() {
        if out.len() >= max_classes {
            *truncated = true;
            return Ok(());
        }
        out.push((acc.clone(), cur));
        return Ok(());
    }
    let (nid, gidx, gb) = guards[idx];
    let not_gb = model.mgr.not(gb)?;
    let f_part = model.mgr.and(cur, not_gb)?;
    if f_part != FALSE {
        acc.push((nid, gidx, false));
        split_by_guards_rec(
            model,
            f_part,
            guards,
            idx + 1,
            acc,
            max_classes,
            truncated,
            out,
        )?;
        acc.pop();
    }
    if out.len() >= max_classes {
        *truncated = true;
        return Ok(());
    }
    let t_part = model.mgr.and(cur, gb)?;
    if t_part != FALSE {
        acc.push((nid, gidx, true));
        split_by_guards_rec(
            model,
            t_part,
            guards,
            idx + 1,
            acc,
            max_classes,
            truncated,
            out,
        )?;
        acc.pop();
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn split_by_tables_rec(
    model: &mut SymbolicModel<'_>,
    cur: Bdd,
    tables: &[&SymbolicTableArmBdds],
    idx: usize,
    acc: &mut Vec<(u16, u16)>,
    wc: bool,
    max_classes: usize,
    truncated: &mut bool,
    out: &mut Vec<TablePartitionEntry>,
) -> Result<(), SymbolicError> {
    if cur == FALSE {
        return Ok(());
    }
    if idx == tables.len() {
        if out.len() >= max_classes {
            *truncated = true;
            return Ok(());
        }
        out.push((acc.clone(), wc, cur));
        return Ok(());
    }
    let tbl = tables[idx];
    for &(tag, is_wc, arm_b) in &tbl.arms {
        if out.len() >= max_classes {
            *truncated = true;
            return Ok(());
        }
        let sub = model.mgr.and(cur, arm_b)?;
        if sub != FALSE {
            acc.push((tbl.table_id, tag));
            split_by_tables_rec(
                model,
                sub,
                tables,
                idx + 1,
                acc,
                wc || is_wc,
                max_classes,
                truncated,
                out,
            )?;
            acc.pop();
        }
    }
    Ok(())
}

pub(crate) fn export_quotient_symbolic_inner(
    prog: &CompiledProgram,
    explicit_var_ids: Option<&[u16]>,
    cfg: SymbolicConfig,
    max_classes: usize,
    max_cubes_per_class: usize,
) -> Result<super::QuotientExportReport, SymbolicError> {
    let mut model = SymbolicModel::build(prog, cfg)?;
    let (reached, layers) = model.compute_reachable()?;
    let (approx_total, exact_total) = model.mgr.sat_count_curr(reached, model.num_state_bits);
    let states_explored = exact_total.unwrap_or(approx_total as u128);

    let var_ids: Vec<u16> = match explicit_var_ids {
        Some(ids) => ids.to_vec(),
        None => {
            let mut varying = jaquay_ir::BitSet256::EMPTY;
            for vid in 0..prog.vars.len() {
                if Some(vid as u16) == prog.loc_var_id {
                    continue;
                }
                if var_varies_in_bdd(&mut model, reached, vid as u16)? {
                    varying.set(vid as u32);
                }
            }
            let mut chosen = super::default_projection_vars(prog, varying);
            if chosen.len() > 1
                && let Some(loc) = prog.loc_var_id
            {
                chosen.retain(|&v| v != loc);
            }
            chosen
        }
    };
    let resolved_var_names: Vec<String> = var_ids
        .iter()
        .map(|&vid| prog.vars[vid as usize].name.clone())
        .collect();

    // Precompute node-match BDDs, per-node guard BDDs, and state-pure reaction table arm BDDs.
    let mut node_bdds = Vec::with_capacity(prog.nodes.len());
    let mut node_guard_bdds: Vec<Vec<(u16, u16, Bdd)>> = Vec::with_capacity(prog.nodes.len());
    for nid in 0..prog.nodes.len() {
        node_bdds.push(build_node_match_bdd(&mut model, nid as u16)?);
        let exprs = super::collect_node_guard_exprs(&prog.nodes[nid]);
        let mut gbdds = Vec::with_capacity(exprs.len());
        for (gidx, ge) in exprs.iter().enumerate() {
            let gb = model.eval_state_pred(ge)?;
            gbdds.push((nid as u16, gidx as u16, gb));
        }
        node_guard_bdds.push(gbdds);
    }
    let table_arm_bdds = build_symbolic_table_arms(&mut model)?;

    // Partition reached by region -> matching_nodes -> dialogue_guards -> table_outcomes.
    let mut region_slices: Vec<(Option<u16>, Bdd)> = Vec::new();
    if let Some(loc_vid) = prog.loc_var_id {
        for r in 0..prog.regions.len() {
            let at_r = model.encode_region_eq(loc_vid, r as u16)?;
            let slice = model.mgr.and(reached, at_r)?;
            if slice != FALSE {
                region_slices.push((Some(r as u16), slice));
            }
        }
    } else if reached != FALSE {
        region_slices.push((None, reached));
    }

    let mut sig_bdds: BTreeMap<super::ReactionSignature, Bdd> = BTreeMap::new();
    let mut truncated = false;

    for (region_opt, reg_bdd) in region_slices {
        let mut matching_tmp = Vec::new();
        let mut node_parts = Vec::new();
        split_by_nodes_rec(
            &mut model,
            reg_bdd,
            &node_bdds,
            0,
            &mut matching_tmp,
            max_classes.saturating_sub(sig_bdds.len()).max(1),
            &mut truncated,
            &mut node_parts,
        )?;
        for (matching_nodes, np_bdd) in node_parts {
            let mut active_guards = Vec::new();
            for &nid in &matching_nodes {
                active_guards.extend_from_slice(&node_guard_bdds[nid as usize]);
            }
            let mut g_acc = Vec::new();
            let mut guard_parts = Vec::new();
            split_by_guards_rec(
                &mut model,
                np_bdd,
                &active_guards,
                0,
                &mut g_acc,
                max_classes.saturating_sub(sig_bdds.len()).max(1),
                &mut truncated,
                &mut guard_parts,
            )?;

            let relevant_tables: Vec<&SymbolicTableArmBdds> = table_arm_bdds
                .iter()
                .filter(|t| match t.node_id {
                    Some(nid) => matching_nodes.binary_search(&nid).is_ok(),
                    None => true,
                })
                .collect();

            for (dialogue_guards, gp_bdd) in guard_parts {
                let mut t_acc = Vec::new();
                let mut table_parts = Vec::new();
                split_by_tables_rec(
                    &mut model,
                    gp_bdd,
                    &relevant_tables,
                    0,
                    &mut t_acc,
                    false,
                    max_classes.saturating_sub(sig_bdds.len()).max(1),
                    &mut truncated,
                    &mut table_parts,
                )?;
                for (table_outcomes, wildcard_hit, cls_bdd) in table_parts {
                    if sig_bdds.len() >= max_classes {
                        truncated = true;
                        break;
                    }
                    let sig = super::ReactionSignature {
                        region: region_opt,
                        matching_nodes: matching_nodes.clone(),
                        dialogue_guards: dialogue_guards.clone(),
                        table_outcomes,
                        wildcard_hit,
                    };
                    sig_bdds.insert(sig, cls_bdd);
                }
            }
        }
    }

    let mut classes = Vec::with_capacity(sig_bdds.len());
    for (class_id, (sig, cls_bdd)) in sig_bdds.into_iter().enumerate() {
        let (approx_c, exact_c) = model.mgr.sat_count_curr(cls_bdd, model.num_state_bits);
        let state_count = exact_c.unwrap_or(approx_c as u128);

        let (leaves, _) =
            project_and_extract_bdd_cubes(&mut model, cls_bdd, &var_ids, max_cubes_per_class)?;
        let cube_labels: Vec<String> = leaves
            .iter()
            .map(|l| super::format_cube_label(&resolved_var_names, &l.constraints))
            .collect();
        let cube_summary = if cube_labels.is_empty() {
            "()".into()
        } else {
            cube_labels.join(" | ")
        };
        let cube_maps: Vec<BTreeMap<String, String>> = leaves
            .iter()
            .map(|l| {
                resolved_var_names
                    .iter()
                    .zip(l.constraints.iter())
                    .map(|(n, c)| (n.clone(), c.format_value()))
                    .collect()
            })
            .collect();

        let obs_mask = super::class_observed_var_mask(prog, &sig.matching_nodes);
        let mut unused_active_vars = Vec::new();
        for vid in 0..prog.vars.len() {
            if obs_mask.contains(vid as u32) {
                continue;
            }
            if var_varies_in_bdd(&mut model, cls_bdd, vid as u16)? {
                unused_active_vars.push(prog.vars[vid].name.clone());
            }
        }

        let (root_opt, _, labels) = model.extract_trace_to(&layers, cls_bdd)?;
        let (witness_trace, trace_replayed) =
            model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
        let matching_nodes: Vec<String> = sig
            .matching_nodes
            .iter()
            .map(|&nid| prog.nodes[nid as usize].title.clone())
            .collect();

        classes.push(super::ReactionQuotientClass {
            class_id,
            backend: "symbolic-robbd".into(),
            truncated,
            region: sig.region.map(|r| prog.regions[r as usize].clone()),
            cube: cube_summary,
            cubes: cube_maps,
            state_count,
            policy_mass: None,
            mdp_max_mass: None,
            smc_policy_mass: None,
            matching_nodes,
            wildcard_hit: sig.wildcard_hit,
            unused_active_vars,
            witness_trace,
            trace_replayed,
        });
    }

    let class_count = classes.len();
    Ok(super::QuotientExportReport {
        backend: "symbolic-robbd".into(),
        vars: resolved_var_names,
        truncated,
        states_explored,
        class_count,
        classes,
        topology: None,
    })
}

