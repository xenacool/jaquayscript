//! Symbolic ROBBD narrative queries: `meaningful_choice`, `reaction_coverage`,
//! reachability-filtered matrix projections, and `jaquay builds --symbolic`.

use super::layout::*;
use super::{Bdd, FALSE, SymbolicConfig, SymbolicError, SymbolicModel, TRUE, eval_expr};
use crate::shared::MatrixEntry;
use crate::{ConvergenceAudit, PropertyReport, Verdict};
use jaquay_ir::{BinaryOp, CompiledProgram, EvalCtx, IrExpr, IrType};
use std::collections::{BTreeMap, BTreeSet, HashSet};

fn format_obs_tuple(t: &[String]) -> String {
    if t.len() == 1 {
        t[0].clone()
    } else {
        format!("({})", t.join(", "))
    }
}

fn enumerate_observable_classes_symbolic(
    model: &mut SymbolicModel<'_>,
    scope: Bdd,
    observables: &[(IrExpr, IrType)],
    cap: usize,
) -> Result<(BTreeMap<Vec<String>, Bdd>, bool), SymbolicError> {
    let mut rem = scope;
    let mut classes: BTreeMap<Vec<String>, Bdd> = BTreeMap::new();
    while rem != FALSE && classes.len() < cap {
        let st = model.decode_state_from_bdd(rem).ok_or_else(|| {
            SymbolicError::Unsupported("failed to decode state for observable projection".into())
        })?;
        let mut tuple_strs = Vec::with_capacity(observables.len());
        let mut eq_bdd = TRUE;
        for (expr, ty) in observables {
            let val = eval_expr(expr, EvalCtx::new(model.prog, &st))
                .map_err(|v| SymbolicError::Unsupported(format!("observable eval error: {v:?}")))?;
            tuple_strs.push(model.prog.format_value(ty, val));
            let eq_expr = IrExpr::Binary(
                BinaryOp::Eq,
                Box::new(expr.clone()),
                Box::new(IrExpr::Const(val)),
            );
            let eb = model.eval_state_pred(&eq_expr)?;
            eq_bdd = model.mgr.and(eq_bdd, eb)?;
        }
        let cls_bdd = model.mgr.and(scope, eq_bdd)?;
        classes.insert(tuple_strs, cls_bdd);
        let n_eq = model.mgr.not(eq_bdd)?;
        let next_rem = model.mgr.and(rem, n_eq)?;
        if next_rem == rem {
            return Err(SymbolicError::Unsupported(
                "observable equality predicate did not eliminate decoded symbolic state".into(),
            ));
        }
        rem = next_rem;
    }
    Ok((classes, rem != FALSE))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_symbolic_meaningful_choice(
    model: &mut SymbolicModel<'_>,
    reached: Bdd,
    layers: &[Bdd],
    name: &str,
    branch_a: &IrExpr,
    branch_b: &IrExpr,
    convergence: &IrExpr,
    observables: &[(IrExpr, IrType)],
    strict: bool,
) -> Result<(PropertyReport, ConvergenceAudit), SymbolicError> {
    let conv_b = model.eval_state_pred(convergence)?;
    let a_b = model.eval_state_pred(branch_a)?;
    let b_b = model.eval_state_pred(branch_b)?;

    let reached_conv = model.mgr.and(reached, conv_b)?;
    let c_a = model.mgr.and(reached_conv, a_b)?;
    let c_b = model.mgr.and(reached_conv, b_b)?;
    let c_ab = model.mgr.or(c_a, c_b)?;

    let (cls_a, trunc_a) = enumerate_observable_classes_symbolic(model, c_a, observables, 4096)?;
    let (cls_b, trunc_b) = enumerate_observable_classes_symbolic(model, c_b, observables, 4096)?;
    let (cls_all, _) = enumerate_observable_classes_symbolic(model, c_ab, observables, 4096)?;

    let mut outcomes = Vec::with_capacity(cls_all.len());
    for (tuple, bdd) in &cls_all {
        let (root_opt, _, labels) = model.extract_trace_to(layers, *bdd)?;
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
        outcomes.push(MatrixEntry {
            tuple: tuple.clone(),
            trace,
            trace_replayed: replayed,
        });
    }
    let audit = ConvergenceAudit {
        property_name: name.to_string(),
        kind: "meaningful_choice".to_string(),
        distinct_outcomes: outcomes.len(),
        outcomes,
    };

    if cls_a.is_empty() || cls_b.is_empty() {
        let missing = match (cls_a.is_empty(), cls_b.is_empty()) {
            (true, true) => "neither branch A nor branch B reached the convergence point",
            (true, false) => "branch A never reached the convergence point",
            (false, true) => "branch B never reached the convergence point",
            _ => unreachable!(),
        };
        return Ok((
            PropertyReport {
                name: name.into(),
                kind: "meaningful_choice".into(),
                verdict: Verdict::Fail,
                detail: format!("{missing} (symbolic ROBBD)"),
                trace: Vec::new(),
                cycle: Vec::new(),
                trace_replayed: false,
            },
            audit,
        ));
    }

    let keys_a: BTreeSet<&Vec<String>> = cls_a.keys().collect();
    let keys_b: BTreeSet<&Vec<String>> = cls_b.keys().collect();

    if strict {
        if let Some(&overlap) = keys_a.intersection(&keys_b).next() {
            let (root_opt, _, labels) = model.extract_trace_to(layers, cls_a[overlap])?;
            let (trace, replayed) =
                model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
            return Ok((
                PropertyReport {
                    name: name.into(),
                    kind: "meaningful_choice".into(),
                    verdict: Verdict::Fail,
                    detail: format!(
                        "illusion-of-choice overlap: both branches can converge with identical observables {} (symbolic ROBBD)",
                        format_obs_tuple(overlap)
                    ),
                    trace,
                    cycle: Vec::new(),
                    trace_replayed: replayed,
                },
                audit,
            ));
        }
        if trunc_a || trunc_b {
            return Ok((
                PropertyReport {
                    name: name.into(),
                    kind: "meaningful_choice".into(),
                    verdict: Verdict::BoundedUnknown,
                    detail: "observable class enumeration cap hit (fail-closed)".into(),
                    trace: Vec::new(),
                    cycle: Vec::new(),
                    trace_replayed: false,
                },
                audit,
            ));
        }
        let (wk, &wb) = cls_a.iter().next().unwrap();
        let (root_opt, _, labels) = model.extract_trace_to(layers, wb)?;
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
        let b_sample = cls_b.keys().next().unwrap();
        return Ok((
            PropertyReport {
                name: name.into(),
                kind: "meaningful_choice".into(),
                verdict: Verdict::Pass,
                detail: format!(
                    "strictly distinct convergence outcomes: branch A ({} outcome(s), e.g. {}) disjoint from branch B ({} outcome(s), e.g. {}) (symbolic ROBBD)",
                    cls_a.len(),
                    format_obs_tuple(wk),
                    cls_b.len(),
                    format_obs_tuple(b_sample)
                ),
                trace,
                cycle: Vec::new(),
                trace_replayed: replayed,
            },
            audit,
        ));
    }

    let diff_a = keys_a.difference(&keys_b).next().copied();
    let diff_b = keys_b.difference(&keys_a).next().copied();
    if let Some(unique) = diff_a.or(diff_b) {
        let tbdd = if diff_a.is_some() {
            cls_a[unique]
        } else {
            cls_b[unique]
        };
        let (root_opt, _, labels) = model.extract_trace_to(layers, tbdd)?;
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
        return Ok((
            PropertyReport {
                name: name.into(),
                kind: "meaningful_choice".into(),
                verdict: Verdict::Pass,
                detail: format!(
                    "meaningful divergence confirmed: branch A has {} outcome(s), branch B has {} outcome(s); distinguishing outcome {} (symbolic ROBBD)",
                    cls_a.len(),
                    cls_b.len(),
                    format_obs_tuple(unique)
                ),
                trace,
                cycle: Vec::new(),
                trace_replayed: replayed,
            },
            audit,
        ));
    }

    let (sk, &sb) = cls_a.iter().next().unwrap();
    let (root_opt, _, labels) = model.extract_trace_to(layers, sb)?;
    let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
    let rendered: Vec<String> = cls_a.keys().map(|k| format_obs_tuple(k)).collect();
    Ok((
        PropertyReport {
            name: name.into(),
            kind: "meaningful_choice".into(),
            verdict: if trunc_a || trunc_b {
                Verdict::BoundedUnknown
            } else {
                Verdict::Fail
            },
            detail: format!(
                "illusion of choice: both branches converge to the exact same observable set [{}] (e.g. {}) (symbolic ROBBD)",
                rendered.join(", "),
                format_obs_tuple(sk)
            ),
            trace,
            cycle: Vec::new(),
            trace_replayed: replayed,
        },
        audit,
    ))
}

pub(super) fn check_symbolic_reaction_coverage(
    model: &mut SymbolicModel<'_>,
    reached: Bdd,
    layers: &[Bdd],
    name: &str,
    convergence: &IrExpr,
    observables: &[(IrExpr, IrType)],
    min_distinct: usize,
) -> Result<(PropertyReport, ConvergenceAudit), SymbolicError> {
    let conv_b = model.eval_state_pred(convergence)?;
    let scope = model.mgr.and(reached, conv_b)?;
    let (classes, truncated) =
        enumerate_observable_classes_symbolic(model, scope, observables, min_distinct.max(4096))?;

    let mut outcomes = Vec::with_capacity(classes.len());
    for (tuple, bdd) in &classes {
        let (root_opt, _, labels) = model.extract_trace_to(layers, *bdd)?;
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
        outcomes.push(MatrixEntry {
            tuple: tuple.clone(),
            trace,
            trace_replayed: replayed,
        });
    }
    let count = outcomes.len();
    let sample_trace = outcomes
        .first()
        .map(|o| (o.trace.clone(), o.trace_replayed))
        .unwrap_or_else(|| (Vec::new(), true));
    let all_replayed = outcomes.iter().all(|o| o.trace_replayed);
    let rendered: Vec<String> = outcomes.iter().map(|o| format_obs_tuple(&o.tuple)).collect();
    let audit = ConvergenceAudit {
        property_name: name.to_string(),
        kind: "reaction_coverage".to_string(),
        distinct_outcomes: count,
        outcomes,
    };

    if count >= min_distinct {
        Ok((
            PropertyReport {
                name: name.into(),
                kind: "reaction_coverage".into(),
                verdict: Verdict::Pass,
                detail: format!(
                    "{count} distinct convergence outcome(s) reached (required >= {min_distinct}): [{}] (symbolic ROBBD)",
                    rendered.join(", ")
                ),
                trace: sample_trace.0,
                cycle: Vec::new(),
                trace_replayed: all_replayed,
            },
            audit,
        ))
    } else {
        Ok((
            PropertyReport {
                name: name.into(),
                kind: "reaction_coverage".into(),
                verdict: if truncated {
                    Verdict::BoundedUnknown
                } else {
                    Verdict::Fail
                },
                detail: format!(
                    "only {count} distinct convergence outcome(s) reached, below min_distinct={min_distinct}: [{}] (symbolic ROBBD)",
                    rendered.join(", ")
                ),
                trace: sample_trace.0,
                cycle: Vec::new(),
                trace_replayed: all_replayed,
            },
            audit,
        ))
    }
}

/// Enumerates all reachable combinations of `var_ids` in `prog` via ROBBD existential projection
/// (`exists other_bits. (reached & scope)`), returning `(tuple_strings, shortest_trace, replayed)`
/// for each reachable combination.
#[allow(clippy::type_complexity)]
pub(crate) fn project_reachable_tuples_symbolic(
    prog: &CompiledProgram,
    var_ids: &[u16],
    at_node: Option<u16>,
    when_expr: Option<&IrExpr>,
    cfg: SymbolicConfig,
    max_entries: usize,
) -> Result<(Vec<(Vec<String>, Vec<crate::TraceStep>, bool)>, bool), SymbolicError> {
    let mut model = SymbolicModel::build(prog, cfg)?;
    let (reached, layers) = model.compute_reachable()?;

    let mut scope = reached;
    if let Some(nid) = at_node {
        // State is either paused inside `nid` OR ready to enter `nid` from its bound location.
        let at_n = model.eval_state_pred(&IrExpr::AtNode(nid))?;
        let mut enter_n = FALSE;
        let node = &prog.nodes[nid as usize];
        if let Some(loc_r) = node.location {
            let not_in = model.not_in_dialogue_bdd()?;
            let at_loc = model.eval_state_pred(&IrExpr::At(loc_r))?;
            let mut g = model.mgr.and(not_in, at_loc)?;
            if let Some(req) = node.requires_expr() {
                let rb = model.eval_state_pred(&req)?;
                g = model.mgr.and(g, rb)?;
            }
            enter_n = g;
        }
        let node_scope = model.mgr.or(at_n, enter_n)?;
        scope = model.mgr.and(scope, node_scope)?;
    }
    if let Some(we) = when_expr {
        let wb = model.eval_state_pred(we)?;
        scope = model.mgr.and(scope, wb)?;
    }

    // Collect `curr` bit indices belonging to the requested variables.
    let mut selected_bits: Vec<u32> = Vec::new();
    let mut selected_set: HashSet<u32> = HashSet::new();
    for &vid in var_ids {
        let mut vbits = Vec::new();
        model.slots[vid as usize].collect_bits(&mut vbits);
        for b in vbits {
            if selected_set.insert(b) {
                selected_bits.push(b);
            }
        }
    }
    let other_curr_vars: Vec<u32> = (0..model.num_state_bits as u32)
        .filter(|b| !selected_set.contains(b))
        .map(|b| b * 2)
        .collect();
    let other_cube = model.mgr.register_cube(&other_curr_vars);

    let mut proj = model.mgr.exists(scope, other_cube)?;
    let mut results = Vec::new();
    let mut truncated = false;

    while proj != FALSE {
        if results.len() >= max_entries {
            truncated = true;
            break;
        }
        let sat = model.mgr.sat_one(proj).unwrap_or_default();
        let mut bit_vals = vec![false; model.num_state_bits];
        for (bdd_var, val) in sat {
            if bdd_var & 1 == 0 {
                let idx = (bdd_var / 2) as usize;
                if idx < bit_vals.len() {
                    bit_vals[idx] = val;
                }
            }
        }
        // Build exact cube over ALL selected bits so don't-care bits only subtract this one tuple.
        let mut tuple_bdd = TRUE;
        for &b in &selected_bits {
            let v = model.mgr.var(b * 2)?;
            let lit = if bit_vals[b as usize] {
                v
            } else {
                model.mgr.not(v)?
            };
            tuple_bdd = model.mgr.and(tuple_bdd, lit)?;
        }

        let tuple_strs: Vec<String> = var_ids
            .iter()
            .map(|&vid| {
                let val = decode_slot(prog, &model.slots[vid as usize], &bit_vals);
                prog.format_value(&prog.vars[vid as usize].ty, val)
            })
            .collect();

        let target = model.mgr.and(scope, tuple_bdd)?;
        let (root_opt, _, labels) = model.extract_trace_to(&layers, target)?;
        let (trace, replayed) = model.format_and_verify_trace(root_opt.as_ref(), &labels, false);
        results.push((tuple_strs, trace, replayed));

        let n_tuple = model.mgr.not(tuple_bdd)?;
        proj = model.mgr.and(proj, n_tuple)?;
    }

    results.sort_by(|a, b| a.0.cmp(&b.0));
    Ok((results, truncated))
}
