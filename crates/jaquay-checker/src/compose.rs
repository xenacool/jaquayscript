//! Compositional Assume-Guarantee verification for linked `.jaq` zones / acts.
//!
//! Soundness theorem proved in `proofs/metatheory/JaquayMetatheory/Composition.lean`:
//! Over an acyclic DAG of zones, verifying each zone `Z_i` from ALL interface valuations
//! satisfying `assumes_on_entry(Z_i)`, verifying `exit_when(Z_i)` reachability +
//! `AG (exit_when(Z_i) => guarantees_on_exit(Z_i))`, and discharging every inter-zone edge
//! `guarantees_on_exit(Z_src) => assumes_on_entry(Z_dst)` proves global safety and
//! cross-act reachability in `O(sum |Z_i|)` states instead of `O(prod |Z_i|)`.

use crate::{CheckConfig, CheckReport, StateGraph, check_program_from_roots_with_graph};
use jaquay_ir::{CompiledProgram, EvalCtx, IrType, Value, WorldState, eval_bool};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ZoneCheckReport {
    pub zone_name: String,
    pub entry_states_count: usize,
    pub exit_states_count: usize,
    pub exit_reachable: bool,
    /// True iff every reachable state in the zone can reach `exit_when`
    /// (`Composition.lean::compositional_noSoftlock` hypothesis `hExitA`).
    pub all_states_can_exit: bool,
    pub exit_guarantee_pass: bool,
    pub exit_guarantee_detail: String,
    pub report: CheckReport,
    pub zone_pass: bool,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ZoneLinkReport {
    pub from_zone: String,
    pub to_zone: String,
    pub exit_valuations_checked: usize,
    pub passed: bool,
    pub detail: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompositionalReport {
    pub acyclic: bool,
    pub topological_order: Vec<String>,
    pub total_additive_states: usize,
    pub estimated_monolithic_product_states: u128,
    pub zones: Vec<ZoneCheckReport>,
    pub links: Vec<ZoneLinkReport>,
    pub errors: Vec<String>,
    pub overall_pass: bool,
}

fn enumerate_scalar_domain(prog: &CompiledProgram, ty: &IrType, cap: usize) -> Result<Vec<Value>, String> {
    match ty {
        IrType::Bool => Ok(vec![Value::Bool(false), Value::Bool(true)]),
        IrType::IntRange { lo, hi } => {
            let span = (*hi as i128 - *lo as i128 + 1).max(0) as usize;
            if span > cap {
                return Err(format!("int[{lo}..{hi}] domain ({span}) exceeds cap {cap}"));
            }
            Ok((*lo..=*hi).map(Value::Int).collect())
        }
        IrType::Region => Ok((0..prog.regions.len() as u16).map(Value::Region).collect()),
        IrType::Enum(eid) => Ok((0..prog.enums[*eid as usize].variants.len() as u16)
            .map(Value::Enum)
            .collect()),
        IrType::RegionSet => {
            let n = prog.regions.len();
            if n >= 20 || (1usize << n) > cap {
                return Err(format!(
                    "set<Region> domain (2^{n}) exceeds entry enumeration cap {cap}"
                ));
            }
            Ok((0..(1u64 << n))
                .map(|m| Value::Set(jaquay_ir::BitSet256::from_u64(m)))
                .collect())
        }
        IrType::Set(eid) => {
            let n = prog.enums[*eid as usize].variants.len();
            if n >= 20 || (1usize << n) > cap {
                return Err(format!(
                    "set<{}> domain (2^{n}) exceeds entry enumeration cap {cap}",
                    prog.enums[*eid as usize].name
                ));
            }
            Ok((0..(1u64 << n))
                .map(|m| Value::Set(jaquay_ir::BitSet256::from_u64(m)))
                .collect())
        }
        IrType::Map { key, value } => {
            let k_len = prog.enums[*key as usize].variants.len();
            let v_vals = enumerate_scalar_domain(prog, value, cap)?;
            let mut packed_list = vec![0u64];
            for k in 0..k_len as u16 {
                let mut next = Vec::new();
                for &p in &packed_list {
                    for &v in &v_vals {
                        if let Some(updated) = prog.map_set(value, p, k, v) {
                            next.push(updated);
                            if next.len() > cap {
                                return Err(format!("map domain exceeds entry enumeration cap {cap}"));
                            }
                        }
                    }
                }
                packed_list = next;
            }
            Ok(packed_list.into_iter().map(Value::Map).collect())
        }
        IrType::List { elem, max_len } => {
            let elem_vals = enumerate_scalar_domain(prog, elem, cap)?;
            let mut out = vec![Value::List {
                len: 0,
                elems: [0u16; 16],
            }];
            let mut frontier = out.clone();
            for l in 1..=(*max_len as usize).min(16) {
                let mut next_frontier = Vec::new();
                for prev in &frontier {
                    let Value::List { elems, .. } = *prev else {
                        unreachable!()
                    };
                    for &ev in &elem_vals {
                        let Some(raw) = prog.list_encode_elem(elem, ev) else {
                            continue;
                        };
                        let mut ne = elems;
                        ne[l - 1] = raw;
                        let item = Value::List {
                            len: l as u8,
                            elems: ne,
                        };
                        out.push(item);
                        next_frontier.push(item);
                        if out.len() > cap {
                            return Err(format!("list domain exceeds entry enumeration cap {cap}"));
                        }
                    }
                }
                frontier = next_frontier;
            }
            Ok(out)
        }
    }
}

/// Enumerates all valid entry states for `prog` by ranging `imports` over their finite domains
/// while keeping local variables at their declared `init`, filtered by `assumes_on_entry`.
fn enumerate_zone_entry_states(
    prog: &CompiledProgram,
    max_states: usize,
) -> Result<Vec<WorldState>, String> {
    let zc = prog
        .zone_contract
        .as_ref()
        .ok_or_else(|| "missing `zone` contract block".to_string())?;

    let mut candidates = vec![prog.initial_state()];
    for &vid in &zc.imports {
        let var = &prog.vars[vid as usize];
        let domain = enumerate_scalar_domain(prog, &var.ty, max_states)?;
        let mut next = Vec::with_capacity(candidates.len().saturating_mul(domain.len()).min(max_states));
        for base in &candidates {
            for &val in &domain {
                let mut st = base.clone();
                st.vars[vid as usize] = val;
                next.push(st);
                if next.len() > max_states {
                    return Err(format!(
                        "zone '{}' entry-state Cartesian product exceeds max_states ({max_states})",
                        zc.name
                    ));
                }
            }
        }
        candidates = next;
    }

    let mut valid = Vec::new();
    for st in candidates {
        let ok = match &zc.assumes_on_entry {
            Some(expr) => eval_bool(expr, EvalCtx::new(prog, &st))
                .map_err(|v| format!("zone '{}' assumes_on_entry evaluation error: {v:?}", zc.name))?,
            None => true,
        };
        if ok {
            valid.push(st);
        }
    }
    Ok(valid)
}

fn types_compatible(
    src: &CompiledProgram,
    src_ty: &IrType,
    dst: &CompiledProgram,
    dst_ty: &IrType,
) -> bool {
    match (src_ty, dst_ty) {
        (IrType::Bool, IrType::Bool) => true,
        (IrType::IntRange { lo: l1, hi: h1 }, IrType::IntRange { lo: l2, hi: h2 }) => {
            l1 == l2 && h1 == h2
        }
        (IrType::RegionSet, IrType::RegionSet) => src.regions == dst.regions,
        (IrType::Enum(e1), IrType::Enum(e2)) | (IrType::Set(e1), IrType::Set(e2)) => {
            src.enums[*e1 as usize].variants == dst.enums[*e2 as usize].variants
        }
        (
            IrType::Map { key: k1, value: v1 },
            IrType::Map { key: k2, value: v2 },
        ) => {
            src.enums[*k1 as usize].variants == dst.enums[*k2 as usize].variants
                && types_compatible(src, v1, dst, v2)
        }
        (
            IrType::List {
                elem: e1,
                max_len: m1,
            },
            IrType::List {
                elem: e2,
                max_len: m2,
            },
        ) => m1 == m2 && types_compatible(src, e1, dst, e2),
        _ => false,
    }
}

/// Compositional Assume-Guarantee verification over an acyclic DAG of linked `.jaq` zones.
pub fn check_zones(zones: &[CompiledProgram], cfg: CheckConfig) -> CompositionalReport {
    let mut errors = Vec::new();
    let mut name_to_idx: HashMap<String, usize> = HashMap::new();

    if zones.is_empty() {
        errors.push("check_zones requires at least one zone program".into());
        return CompositionalReport {
            acyclic: true,
            topological_order: Vec::new(),
            total_additive_states: 0,
            estimated_monolithic_product_states: 0,
            zones: Vec::new(),
            links: Vec::new(),
            errors,
            overall_pass: false,
        };
    }

    for (i, prog) in zones.iter().enumerate() {
        let Some(zc) = &prog.zone_contract else {
            errors.push(format!("zone #{i} is missing a `zone <Name> {{ ... }}` contract block"));
            continue;
        };
        if name_to_idx.insert(zc.name.clone(), i).is_some() {
            errors.push(format!("duplicate zone name '{}'", zc.name));
        }
    }

    if !errors.is_empty() {
        return CompositionalReport {
            acyclic: false,
            topological_order: Vec::new(),
            total_additive_states: 0,
            estimated_monolithic_product_states: 0,
            zones: Vec::new(),
            links: Vec::new(),
            errors,
            overall_pass: false,
        };
    }

    // 1. Validate all `transitions_to` targets and run Kahn's topological sort (I-R3: fail closed on cycles)
    let n = zones.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg: Vec<usize> = vec![0; n];
    for (i, prog) in zones.iter().enumerate() {
        let zc = prog.zone_contract.as_ref().unwrap();
        for target in &zc.transitions_to {
            let Some(&j) = name_to_idx.get(target) else {
                errors.push(format!(
                    "zone '{}' declares `transitions_to: {target}`, but no zone named '{target}' was provided",
                    zc.name
                ));
                continue;
            };
            adj[i].push(j);
            indeg[j] += 1;
        }
    }

    let mut q: VecDeque<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut topo_indices = Vec::with_capacity(n);
    while let Some(u) = q.pop_front() {
        topo_indices.push(u);
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                q.push_back(v);
            }
        }
    }

    let acyclic = topo_indices.len() == n;
    if !acyclic {
        errors.push(
            "circular assume-guarantee dependency detected among zones (`transitions_to` must form a DAG; failing closed per I-R3)"
                .into(),
        );
        return CompositionalReport {
            acyclic: false,
            topological_order: Vec::new(),
            total_additive_states: 0,
            estimated_monolithic_product_states: 0,
            zones: Vec::new(),
            links: Vec::new(),
            errors,
            overall_pass: false,
        };
    }

    let topological_order: Vec<String> = topo_indices
        .iter()
        .map(|&i| zones[i].zone_contract.as_ref().unwrap().name.clone())
        .collect();

    // 2. Verify each zone individually from ALL valid entry valuations
    let mut zone_reports: Vec<Option<ZoneCheckReport>> = vec![None; n];
    let mut exit_states_per_zone: Vec<Vec<WorldState>> = vec![Vec::new(); n];
    let mut entry_set_per_zone: Vec<HashSet<WorldState>> = vec![HashSet::new(); n];

    for &i in &topo_indices {
        let prog = &zones[i];
        let zc = prog.zone_contract.as_ref().unwrap();
        let entry_states = match enumerate_zone_entry_states(prog, cfg.max_states) {
            Ok(v) => v,
            Err(e) => {
                errors.push(e);
                continue;
            }
        };
        if entry_states.is_empty() {
            errors.push(format!(
                "zone '{}' has 0 valid entry states (`assumes_on_entry` is unsatisfiable — vacuous contract rejected per I-R3)",
                zc.name
            ));
            continue;
        }
        entry_set_per_zone[i] = entry_states.iter().cloned().collect();
        let entry_count = entry_states.len();

        let (rep, graph): (CheckReport, StateGraph) =
            check_program_from_roots_with_graph(prog, entry_states, cfg);

        let mut exit_states = Vec::new();
        let mut exit_guarantee_pass = true;
        let mut exit_guarantee_detail = "no exit_when declared (terminal zone)".to_string();
        let mut exit_reachable = true;
        let mut all_states_can_exit = true;

        if let Some(exit_expr) = &zc.exit_when {
            if graph.truncated {
                exit_reachable = false;
                all_states_can_exit = false;
                exit_guarantee_pass = false;
                exit_guarantee_detail =
                    "BOUNDED/UNKNOWN: state budget truncated before exhausting zone".into();
            } else {
                let mut violated_exit: Option<String> = None;
                let mut exit_ids = Vec::new();
                for (sid, st) in graph.states.iter().enumerate() {
                    if eval_bool(exit_expr, EvalCtx::new(prog, st)).unwrap_or(false) {
                        exit_ids.push(sid);
                        exit_states.push(st.clone());
                        if let Some(guar_expr) = &zc.guarantees_on_exit
                            && violated_exit.is_none()
                            && !eval_bool(guar_expr, EvalCtx::new(prog, st)).unwrap_or(false)
                        {
                            violated_exit = Some(prog.format_state(st));
                        }
                    }
                }
                // Backward `EF(exit_when)` over `graph.preds` to check `Composition.lean` `hExitA`:
                // `∀ a, Reachable A a → CanReach A exitA a`.
                let mut can_reach_exit = vec![false; graph.states.len()];
                let mut bq = VecDeque::new();
                for &sid in &exit_ids {
                    can_reach_exit[sid] = true;
                    bq.push_back(sid);
                }
                while let Some(cur) = bq.pop_front() {
                    for &pred in &graph.preds[cur] {
                        if !can_reach_exit[pred] {
                            can_reach_exit[pred] = true;
                            bq.push_back(pred);
                        }
                    }
                }
                let trapped_sid = can_reach_exit.iter().position(|&ok| !ok);
                all_states_can_exit = trapped_sid.is_none();

                let is_non_terminal = !zc.transitions_to.is_empty();
                exit_reachable = !exit_states.is_empty() && (!is_non_terminal || all_states_can_exit);
                if exit_states.is_empty() {
                    exit_guarantee_pass = false;
                    exit_guarantee_detail = format!(
                        "exit_when is NEVER reachable in zone '{}' (dead act boundary)",
                        zc.name
                    );
                } else if is_non_terminal && let Some(tid) = trapped_sid {
                    exit_guarantee_pass = false;
                    exit_guarantee_detail = format!(
                        "intra-zone softlock in non-terminal zone '{}': reachable state ({}) cannot reach exit_when (violates Composition.lean::compositional_noSoftlock hExitA)",
                        zc.name,
                        prog.format_state(&graph.states[tid])
                    );
                } else if let Some(bad) = violated_exit {
                    exit_guarantee_pass = false;
                    exit_guarantee_detail = format!(
                        "guarantees_on_exit violated at reachable exit state ({bad})"
                    );
                } else {
                    exit_guarantee_detail = format!(
                        "held across all {} reachable exit state(s)",
                        exit_states.len()
                    );
                }
            }
        } else if !zc.transitions_to.is_empty() {
            exit_reachable = false;
            all_states_can_exit = false;
            exit_guarantee_pass = false;
            exit_guarantee_detail = format!(
                "zone '{}' has outgoing `transitions_to` but declares no `exit_when` predicate",
                zc.name
            );
        }

        let zone_pass = rep.overall_pass && exit_reachable && exit_guarantee_pass;
        exit_states_per_zone[i] = exit_states;
        zone_reports[i] = Some(ZoneCheckReport {
            zone_name: zc.name.clone(),
            entry_states_count: entry_count,
            exit_states_count: exit_states_per_zone[i].len(),
            exit_reachable,
            all_states_can_exit,
            exit_guarantee_pass,
            exit_guarantee_detail,
            report: rep,
            zone_pass,
        });
    }

    // 3. Discharge every inter-zone link `src -> dst`
    let mut links = Vec::new();
    for &src_i in &topo_indices {
        let src_prog = &zones[src_i];
        let src_zc = src_prog.zone_contract.as_ref().unwrap();
        let src_exports_by_name: BTreeMap<&str, u16> = src_zc
            .exports
            .iter()
            .map(|&vid| (src_prog.vars[vid as usize].name.as_str(), vid))
            .collect();

        for &dst_i in &adj[src_i] {
            let dst_prog = &zones[dst_i];
            let dst_zc = dst_prog.zone_contract.as_ref().unwrap();

            // Check interface variable compatibility
            let mut binding_pairs: Vec<(u16, u16)> = Vec::new();
            let mut iface_err: Option<String> = None;
            for &dst_vid in &dst_zc.imports {
                let dst_var = &dst_prog.vars[dst_vid as usize];
                let Some(&src_vid) = src_exports_by_name.get(dst_var.name.as_str()) else {
                    iface_err = Some(format!(
                        "zone '{}' imports '{}', which is not exported by upstream zone '{}'",
                        dst_zc.name, dst_var.name, src_zc.name
                    ));
                    break;
                };
                let src_var = &src_prog.vars[src_vid as usize];
                if !types_compatible(src_prog, &src_var.ty, dst_prog, &dst_var.ty) {
                    iface_err = Some(format!(
                        "interface type mismatch for '{}': '{}' has {:?} vs '{}' has {:?}",
                        dst_var.name, src_zc.name, src_var.ty, dst_zc.name, dst_var.ty
                    ));
                    break;
                }
                binding_pairs.push((src_vid, dst_vid));
            }

            if let Some(err) = iface_err {
                links.push(ZoneLinkReport {
                    from_zone: src_zc.name.clone(),
                    to_zone: dst_zc.name.clone(),
                    exit_valuations_checked: 0,
                    passed: false,
                    detail: err,
                });
                continue;
            }

            let exits = &exit_states_per_zone[src_i];
            if exits.is_empty() {
                links.push(ZoneLinkReport {
                    from_zone: src_zc.name.clone(),
                    to_zone: dst_zc.name.clone(),
                    exit_valuations_checked: 0,
                    passed: false,
                    detail: format!("upstream zone '{}' has 0 reachable exit states", src_zc.name),
                });
                continue;
            }

            let mut checked = 0usize;
            let mut failure: Option<String> = None;
            let mut seen_projected: HashSet<Vec<Value>> = HashSet::new();

            for exit_st in exits {
                let proj: Vec<Value> = binding_pairs
                    .iter()
                    .map(|&(sv, _)| exit_st.vars[sv as usize])
                    .collect();
                if !seen_projected.insert(proj) {
                    continue;
                }
                checked += 1;
                let mut dst_entry = dst_prog.initial_state();
                for &(sv, dv) in &binding_pairs {
                    dst_entry.vars[dv as usize] = exit_st.vars[sv as usize];
                }
                let assumes_ok = match &dst_zc.assumes_on_entry {
                    Some(e) => eval_bool(e, EvalCtx::new(dst_prog, &dst_entry)).unwrap_or(false),
                    None => true,
                };
                if !assumes_ok || !entry_set_per_zone[dst_i].contains(&dst_entry) {
                    failure = Some(format!(
                        "exit valuation from '{}' ({}) violates `assumes_on_entry` of '{}'",
                        src_zc.name,
                        src_prog.format_state(exit_st),
                        dst_zc.name
                    ));
                    break;
                }
            }

            match failure {
                Some(msg) => links.push(ZoneLinkReport {
                    from_zone: src_zc.name.clone(),
                    to_zone: dst_zc.name.clone(),
                    exit_valuations_checked: checked,
                    passed: false,
                    detail: msg,
                }),
                None => links.push(ZoneLinkReport {
                    from_zone: src_zc.name.clone(),
                    to_zone: dst_zc.name.clone(),
                    exit_valuations_checked: checked,
                    passed: true,
                    detail: format!(
                        "discharged: all {checked} distinct reachable exit valuation(s) satisfy `{}.assumes_on_entry`",
                        dst_zc.name
                    ),
                }),
            }
        }
    }

    let ordered_zones: Vec<ZoneCheckReport> = topo_indices
        .iter()
        .filter_map(|&i| zone_reports[i].take())
        .collect();

    let total_additive_states: usize = ordered_zones
        .iter()
        .map(|z| z.report.states_explored)
        .sum();
    let estimated_monolithic_product_states: u128 = ordered_zones
        .iter()
        .fold(1u128, |acc, z| acc.saturating_mul(z.report.states_explored.max(1) as u128));

    let overall_pass = errors.is_empty()
        && acyclic
        && ordered_zones.len() == n
        && ordered_zones.iter().all(|z| z.zone_pass)
        && links.iter().all(|l| l.passed);

    CompositionalReport {
        acyclic,
        topological_order,
        total_additive_states,
        estimated_monolithic_product_states,
        zones: ordered_zones,
        links,
        errors,
        overall_pass,
    }
}
