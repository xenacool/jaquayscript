//! Bidirectional NavMap contract verification via sound Gate Abstraction and explicit reachable BFS.

use crate::explore::Exploration;
use jaquay_ir::{
    BinaryOp, BitSet256, CompiledProgram, IrExpr, IrType, MAX_BITSET_BITS, StateVars, Value,
    WorldState,
};
use std::collections::{BTreeMap, BTreeSet, HashSet};

/// Default maximum projected gate-configuration Cartesian product for Gate-Abstraction NavMap
/// verification before transparently falling back to explicit reachable BFS.
pub const DEFAULT_MAX_GATE_CONFIGS: usize = 65_536;

// ---------------------------------------------------------------------------------------------
// Exhaustive NavMap contract verification across EVERY reachable world state
// ---------------------------------------------------------------------------------------------

/// Which verification strategy proved the NavMap bijection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NavMapVerificationMode {
    /// Universal over-approximation over all projected gate-variable configurations.
    /// Sound for every reachable state under the assumption that the host `walkable` callback
    /// depends only on `(from, to)` and `gate_vars`.
    GateAbstraction {
        gate_vars: Vec<String>,
        gate_product: usize,
    },
    /// Explicit reachable-state BFS (`Exploration::explore`).
    ExplicitReachableBfs,
}

/// Coverage receipt for a successful exhaustive NavMap verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NavMapCoverage {
    /// Reachable product states explored (or projected gate configurations in Gate-Abstraction mode).
    pub states_explored: usize,
    /// Distinct (vars, in_dialogue, spec adjacency) configurations shown to the engine.
    pub configurations_checked: usize,
    /// Total `navmesh_edge_walkable` queries issued.
    pub edge_queries: usize,
    /// Ordered region pairs open in at least one checked state.
    pub open_pairs: Vec<(u16, u16)>,
    /// Ordered region pairs open in some checked states and closed in others.
    pub gated_pairs: Vec<(u16, u16)>,
    /// Verification strategy that produced this coverage receipt.
    pub mode: NavMapVerificationMode,
}

/// Projected dependency on a single state variable used by Gate-Abstraction NavMap verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NavGateVarDep {
    /// Entire finite domain of the state variable is enumerated.
    Full,
    /// Only specific constant keys of a `map<K, V>` variable are read by nav guards.
    MapKeys(BTreeSet<u16>),
    /// Only specific constant member bits of a `set<E>` / `set<Region>` variable are read.
    SetBits(BTreeSet<u16>),
}

/// Static dependency-projection plan extracted from `CompiledProgram::nav_edges` guards.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NavGatePlan {
    /// Ordered map from `var_id` to its projected dependency kind.
    pub deps: BTreeMap<u16, NavGateVarDep>,
    /// Exact Cartesian product of all projected gate domains.
    pub gate_product: u128,
}

/// Reason why Gate-Abstraction cannot be applied and must fall back to explicit BFS.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NavGateFallbackReason {
    /// A nav guard reads non-local state (`Visited`, `VisitCount`, `AtNode`, `InDialogue`,
    /// `Enabled`, `At`, `Adjacent`, `Reachable`, `CanReach`, `PrimedVar`, `OldVar`, `Local`).
    NonLocalGuard(&'static str),
    /// Projected Cartesian product of gate domains exceeds `max_gate_configs`.
    ExceedsCap { product: u128, cap: usize },
    /// An extra dependency variable ID is out of range for `prog.vars`.
    InvalidExtraVar(u16),
}

fn collect_nav_guard_deps(
    prog: &CompiledProgram,
    expr: &IrExpr,
    deps: &mut BTreeMap<u16, NavGateVarDep>,
) -> Result<(), NavGateFallbackReason> {
    let mark_full = |deps: &mut BTreeMap<u16, NavGateVarDep>, vid: u16| {
        deps.insert(vid, NavGateVarDep::Full);
    };
    match expr {
        IrExpr::Const(_) | IrExpr::QuantVar(_) => Ok(()),
        IrExpr::Var(vid) => {
            mark_full(deps, *vid);
            Ok(())
        }
        IrExpr::PrimedVar(_) => Err(NavGateFallbackReason::NonLocalGuard("PrimedVar")),
        IrExpr::OldVar(_) => Err(NavGateFallbackReason::NonLocalGuard("OldVar")),
        IrExpr::Local(_) => Err(NavGateFallbackReason::NonLocalGuard("Local")),
        IrExpr::At(_) => Err(NavGateFallbackReason::NonLocalGuard("At")),
        IrExpr::Adjacent(_, _) => Err(NavGateFallbackReason::NonLocalGuard("Adjacent")),
        IrExpr::Reachable(_, _) => Err(NavGateFallbackReason::NonLocalGuard("Reachable")),
        IrExpr::CanReach(_) => Err(NavGateFallbackReason::NonLocalGuard("CanReach")),
        IrExpr::Visited(_) => Err(NavGateFallbackReason::NonLocalGuard("Visited")),
        IrExpr::VisitCount(_) => Err(NavGateFallbackReason::NonLocalGuard("VisitCount")),
        IrExpr::AtNode(_) => Err(NavGateFallbackReason::NonLocalGuard("AtNode")),
        IrExpr::InDialogue => Err(NavGateFallbackReason::NonLocalGuard("InDialogue")),
        IrExpr::Enabled(_) => Err(NavGateFallbackReason::NonLocalGuard("Enabled")),
        IrExpr::Index { map, key, .. } => {
            if let (IrExpr::Var(vid), IrExpr::Const(Value::Enum(k))) = (map.as_ref(), key.as_ref())
                && matches!(prog.vars.get(*vid as usize).map(|v| &v.ty), Some(IrType::Map { .. }))
            {
                match deps.get_mut(vid) {
                    Some(NavGateVarDep::Full) => {}
                    Some(NavGateVarDep::MapKeys(keys)) => {
                        keys.insert(*k);
                    }
                    _ => {
                        let mut keys = BTreeSet::new();
                        keys.insert(*k);
                        deps.insert(*vid, NavGateVarDep::MapKeys(keys));
                    }
                }
                return Ok(());
            }
            collect_nav_guard_deps(prog, map, deps)?;
            collect_nav_guard_deps(prog, key, deps)
        }
        IrExpr::Binary(op, lhs, rhs) => {
            if matches!(op, BinaryOp::In | BinaryOp::NotIn)
                && let (
                    IrExpr::Const(Value::Enum(bit) | Value::Region(bit)),
                    IrExpr::Var(vid),
                ) = (lhs.as_ref(), rhs.as_ref())
                && matches!(
                    prog.vars.get(*vid as usize).map(|v| &v.ty),
                    Some(IrType::Set(_) | IrType::RegionSet)
                )
            {
                match deps.get_mut(vid) {
                    Some(NavGateVarDep::Full) => {}
                    Some(NavGateVarDep::SetBits(bits)) => {
                        bits.insert(*bit);
                    }
                    _ => {
                        let mut bits = BTreeSet::new();
                        bits.insert(*bit);
                        deps.insert(*vid, NavGateVarDep::SetBits(bits));
                    }
                }
                return Ok(());
            }
            collect_nav_guard_deps(prog, lhs, deps)?;
            collect_nav_guard_deps(prog, rhs, deps)
        }
        other => match other.try_for_each_child(&mut |child| {
            match collect_nav_guard_deps(prog, child, deps) {
                Ok(()) => std::ops::ControlFlow::Continue(()),
                Err(e) => std::ops::ControlFlow::Break(e),
            }
        }) {
            std::ops::ControlFlow::Continue(()) => Ok(()),
            std::ops::ControlFlow::Break(e) => Err(e),
        },
    }
}

fn type_domain_cardinality(prog: &CompiledProgram, ty: &IrType) -> u128 {
    match ty {
        IrType::Bool => 2,
        IrType::IntRange { lo, hi } => ((*hi as i128) - (*lo as i128) + 1).max(1) as u128,
        IrType::Region => prog.regions.len().max(1) as u128,
        IrType::Enum(eid) => prog.enums[*eid as usize].variants.len().max(1) as u128,
        IrType::RegionSet => {
            let n = prog.regions.len();
            if n >= 127 { u128::MAX } else { 1u128 << n }
        }
        IrType::Set(eid) => {
            let n = prog.enums[*eid as usize].variants.len();
            if n >= 127 { u128::MAX } else { 1u128 << n }
        }
        IrType::Map { key, value } => {
            let k_len = prog.enums[*key as usize].variants.len();
            let v_card = type_domain_cardinality(prog, value);
            let mut acc = 1u128;
            for _ in 0..k_len {
                acc = acc.saturating_mul(v_card);
            }
            acc
        }
        IrType::List { elem, max_len } => {
            let e_card = type_domain_cardinality(prog, elem);
            let mut total = 1u128; // empty list
            let mut pow = 1u128;
            for _ in 1..=(*max_len as usize) {
                pow = pow.saturating_mul(e_card);
                total = total.saturating_add(pow);
            }
            total
        }
    }
}

fn dep_cardinality(prog: &CompiledProgram, vid: u16, dep: &NavGateVarDep) -> u128 {
    let ty = &prog.vars[vid as usize].ty;
    match (ty, dep) {
        (IrType::Map { value, .. }, NavGateVarDep::MapKeys(keys)) => {
            let v_card = type_domain_cardinality(prog, value);
            let mut acc = 1u128;
            for _ in 0..keys.len() {
                acc = acc.saturating_mul(v_card);
            }
            acc
        }
        (IrType::Set(_) | IrType::RegionSet, NavGateVarDep::SetBits(bits)) => {
            if bits.len() >= 127 {
                u128::MAX
            } else {
                1u128 << bits.len()
            }
        }
        _ => type_domain_cardinality(prog, ty),
    }
}

fn enumerate_type_values(prog: &CompiledProgram, ty: &IrType, cap: usize) -> Result<Vec<Value>, usize> {
    match ty {
        IrType::Bool => Ok(vec![Value::Bool(false), Value::Bool(true)]),
        IrType::IntRange { lo, hi } => {
            let span = ((*hi as i128) - (*lo as i128) + 1).max(0) as u128;
            if span > cap as u128 {
                return Err(cap);
            }
            Ok((*lo..=*hi).map(Value::Int).collect())
        }
        IrType::Region => Ok((0..prog.regions.len() as u16).map(Value::Region).collect()),
        IrType::Enum(eid) => Ok((0..prog.enums[*eid as usize].variants.len() as u16)
            .map(Value::Enum)
            .collect()),
        IrType::RegionSet => {
            let n = prog.regions.len();
            if n >= 64 || (1u128 << n) > cap as u128 {
                return Err(cap);
            }
            Ok((0..(1u64 << n))
                .map(|m| Value::Set(BitSet256::from_u64(m)))
                .collect())
        }
        IrType::Set(eid) => {
            let n = prog.enums[*eid as usize].variants.len();
            if n >= 64 || (1u128 << n) > cap as u128 {
                return Err(cap);
            }
            Ok((0..(1u64 << n))
                .map(|m| Value::Set(BitSet256::from_u64(m)))
                .collect())
        }
        IrType::Map { key, value } => {
            let k_len = prog.enums[*key as usize].variants.len();
            let v_vals = enumerate_type_values(prog, value, cap)?;
            let mut packed_list = vec![0u64];
            for k in 0..k_len as u16 {
                let mut next = Vec::new();
                for &p in &packed_list {
                    for &v in &v_vals {
                        if let Some(updated) = prog.map_set(value, p, k, v) {
                            next.push(updated);
                            if next.len() > cap {
                                return Err(cap);
                            }
                        }
                    }
                }
                packed_list = next;
            }
            Ok(packed_list.into_iter().map(Value::Map).collect())
        }
        IrType::List { elem, max_len } => {
            let e_vals = enumerate_type_values(prog, elem, cap)?;
            let mut out = vec![Value::List {
                len: 0,
                elems: [0u16; jaquay_ir::MAX_LIST_LEN],
            }];
            let mut frontier = out.clone();
            for l in 1..=(*max_len as usize).min(jaquay_ir::MAX_LIST_LEN) {
                let mut next_frontier = Vec::new();
                for prev in &frontier {
                    let Value::List { elems, .. } = *prev else {
                        unreachable!()
                    };
                    for &ev in &e_vals {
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
                            return Err(cap);
                        }
                    }
                }
                frontier = next_frontier;
            }
            Ok(out)
        }
    }
}

fn enumerate_dep_values(
    prog: &CompiledProgram,
    vid: u16,
    dep: &NavGateVarDep,
    init_val: Value,
    cap: usize,
) -> Result<Vec<Value>, usize> {
    let ty = &prog.vars[vid as usize].ty;
    match (ty, dep, init_val) {
        (IrType::Map { value, .. }, NavGateVarDep::MapKeys(keys), Value::Map(base_packed)) => {
            let v_vals = enumerate_type_values(prog, value, cap)?;
            let mut packed_list = vec![base_packed];
            for &k in keys {
                let mut next = Vec::new();
                for &p in &packed_list {
                    for &v in &v_vals {
                        if let Some(updated) = prog.map_set(value, p, k, v) {
                            next.push(updated);
                            if next.len() > cap {
                                return Err(cap);
                            }
                        }
                    }
                }
                packed_list = next;
            }
            Ok(packed_list.into_iter().map(Value::Map).collect())
        }
        (IrType::Set(_) | IrType::RegionSet, NavGateVarDep::SetBits(bits), Value::Set(base_mask)) => {
            if bits.len() >= 64 || (1u128 << bits.len()) > cap as u128 {
                return Err(cap);
            }
            let mut masks = vec![base_mask];
            for &bit in bits {
                let mut next = Vec::with_capacity(masks.len() * 2);
                for m in masks {
                    next.push(m.remove(bit as u32));
                    next.push(m.insert(bit as u32));
                }
                masks = next;
            }
            Ok(masks.into_iter().map(Value::Set).collect())
        }
        _ => enumerate_type_values(prog, ty, cap),
    }
}

/// Inspects `prog.nav_edges` guards (plus optional host-supplied `extra_dep_vars`) to extract
/// the exact dependency-projected Gate-Abstraction plan, or returns a concrete fallback reason.
pub fn extract_nav_gate_plan(
    prog: &CompiledProgram,
    extra_dep_vars: &[u16],
    max_gate_configs: usize,
) -> Result<NavGatePlan, NavGateFallbackReason> {
    let mut deps: BTreeMap<u16, NavGateVarDep> = BTreeMap::new();
    for edge in &prog.nav_edges {
        collect_nav_guard_deps(prog, &edge.guard, &mut deps)?;
    }
    for &vid in extra_dep_vars {
        if (vid as usize) >= prog.vars.len() {
            return Err(NavGateFallbackReason::InvalidExtraVar(vid));
        }
        deps.insert(vid, NavGateVarDep::Full);
    }
    let mut product: u128 = 1;
    for (&vid, dep) in &deps {
        product = product.saturating_mul(dep_cardinality(prog, vid, dep));
        if product > max_gate_configs as u128 {
            return Err(NavGateFallbackReason::ExceedsCap {
                product,
                cap: max_gate_configs,
            });
        }
    }
    Ok(NavGatePlan {
        deps,
        gate_product: product,
    })
}

fn format_gate_dep_label(prog: &CompiledProgram, vid: u16, dep: &NavGateVarDep) -> String {
    let v = &prog.vars[vid as usize];
    match (&v.ty, dep) {
        (IrType::Map { key, .. }, NavGateVarDep::MapKeys(keys)) => {
            let ke = &prog.enums[*key as usize];
            let ks: Vec<&str> = keys.iter().map(|&k| ke.variants[k as usize].as_str()).collect();
            format!("{}[{}]", v.name, ks.join(","))
        }
        (IrType::Set(eid), NavGateVarDep::SetBits(bits)) => {
            let en = &prog.enums[*eid as usize];
            let bs: Vec<&str> = bits.iter().map(|&b| en.variants[b as usize].as_str()).collect();
            format!("{}{{{}}}", v.name, bs.join(","))
        }
        (IrType::RegionSet, NavGateVarDep::SetBits(bits)) => {
            let bs: Vec<&str> = bits.iter().map(|&b| prog.regions[b as usize].as_str()).collect();
            format!("{}{{{}}}", v.name, bs.join(","))
        }
        _ => v.name.clone(),
    }
}

/// Sound dependency-projected Gate-Abstraction NavMap verifier with transparent explicit-BFS
/// fallback.
///
/// When all `nav_edges` guards are state-local and the projected gate-domain Cartesian product
/// fits within `max_gate_configs`, exhaustively checks `open_nav_adjacency` against `walkable`
/// across every projected gate configuration (proving bijection across all reachable states in
/// milliseconds, even for >1M-state worlds, under the assumption that `walkable` depends only on
/// `(from, to)`, the nav-guard variables, and `extra_dep_vars`).
///
/// Falls back transparently to [`verify_navmap_reachable_with`] (explicit reachable BFS) when
/// guards use non-local predicates (`Visited`, `Enabled`, `InDialogue`, etc.) or exceed
/// `max_gate_configs`, reporting the verification mode in `NavMapCoverage.mode`.
pub fn verify_navmap_gate_abstracted_with(
    prog: &CompiledProgram,
    max_states: usize,
    max_gate_configs: usize,
    extra_dep_vars: &[u16],
    walkable: &mut dyn FnMut(&WorldState, u16, u16) -> bool,
) -> Result<NavMapCoverage, Vec<String>> {
    let plan = match extract_nav_gate_plan(prog, extra_dep_vars, max_gate_configs) {
        Ok(p) => p,
        Err(NavGateFallbackReason::InvalidExtraVar(vid)) => {
            return Err(vec![format!(
                "Gate-Abstraction NavMap verification error: extra dependency var id {vid} is out of range (program has {} vars)",
                prog.vars.len()
            )]);
        }
        Err(NavGateFallbackReason::NonLocalGuard(_))
        | Err(NavGateFallbackReason::ExceedsCap { .. }) => {
            return verify_navmap_reachable_with(prog, max_states, walkable);
        }
    };

    let base_state = prog.initial_state();
    let mut domains: Vec<(u16, Vec<Value>)> = Vec::with_capacity(plan.deps.len());
    for (&vid, dep) in &plan.deps {
        match enumerate_dep_values(prog, vid, dep, base_state.vars[vid as usize], max_gate_configs) {
            Ok(vals) => domains.push((vid, vals)),
            Err(_) => return verify_navmap_reachable_with(prog, max_states, walkable),
        }
    }

    let n = prog.regions.len().min(MAX_BITSET_BITS);
    let mut errors = Vec::new();
    let mut open_closed = vec![[0usize; 2]; n * n];
    // (from, to, is_bypass) -> (first witness state summary, mismatch count)
    let mut mismatches: BTreeMap<(u16, u16, bool), (String, usize)> = BTreeMap::new();
    let mut configurations_checked = 0usize;
    let mut edge_queries = 0usize;

    let mut cur_state = base_state;
    let mut indices = vec![0usize; domains.len()];
    let mut done = false;
    while !done {
        for (slot_idx, &(vid, ref vals)) in domains.iter().enumerate() {
            cur_state.vars.set(vid as usize, vals[indices[slot_idx]]);
        }
        configurations_checked += 1;
        match jaquay_ir::open_nav_adjacency(prog, &cur_state) {
            Ok(adj) => {
                for from in 0..n {
                    for to in 0..n {
                        if from == to {
                            continue;
                        }
                        let spec_open = adj[from].contains(to as u32);
                        let engine_open = walkable(&cur_state, from as u16, to as u16);
                        edge_queries += 1;
                        open_closed[from * n + to][usize::from(!spec_open)] += 1;
                        if spec_open != engine_open {
                            let e = mismatches
                                .entry((from as u16, to as u16, !spec_open))
                                .or_insert_with(|| (prog.format_state(&cur_state), 0));
                            e.1 += 1;
                        }
                    }
                }
            }
            Err(v) => {
                errors.push(format!(
                    "NavMap guard evaluation failed in gate-abstracted configuration ({}): {v:?}",
                    prog.format_state(&cur_state)
                ));
            }
        }

        // Advance mixed-radix odometer over `domains`
        done = true;
        for pos in (0..domains.len()).rev() {
            indices[pos] += 1;
            if indices[pos] < domains[pos].1.len() {
                done = false;
                break;
            }
            indices[pos] = 0;
        }
    }

    for ((from, to, bypass), (witness_state, count)) in &mismatches {
        let (a, b) = (&prog.regions[*from as usize], &prog.regions[*to as usize]);
        let witness = format!(
            "{count} gate-abstracted configuration(s); first witness ({witness_state})"
        );
        if *bypass {
            errors.push(format!(
                "NavMap bypass: spec expects {a} -> {b} CLOSED, but engine navmesh allows walking through! [{witness}]"
            ));
        } else {
            errors.push(format!(
                "NavMap mismatch: spec expects {a} -> {b} OPEN, but engine navmesh is blocked [{witness}]"
            ));
        }
    }

    if !errors.is_empty() {
        return Err(errors);
    }

    let mut open_pairs = Vec::new();
    let mut gated_pairs = Vec::new();
    for from in 0..n {
        for to in 0..n {
            let [open, closed] = open_closed[from * n + to];
            if open > 0 {
                open_pairs.push((from as u16, to as u16));
                if closed > 0 {
                    gated_pairs.push((from as u16, to as u16));
                }
            }
        }
    }

    let gate_vars: Vec<String> = plan
        .deps
        .iter()
        .map(|(&vid, dep)| format_gate_dep_label(prog, vid, dep))
        .collect();
    let gate_product = plan.gate_product as usize;

    Ok(NavMapCoverage {
        states_explored: gate_product,
        configurations_checked,
        edge_queries,
        open_pairs,
        gated_pairs,
        mode: NavMapVerificationMode::GateAbstraction {
            gate_vars,
            gate_product,
        },
    })
}

/// Convenience wrapper for [`verify_navmap_gate_abstracted_with`] using
/// [`DEFAULT_MAX_GATE_CONFIGS`] and no extra host-side variable dependencies.
pub fn verify_navmap_gate_abstracted(
    prog: &CompiledProgram,
    max_states: usize,
    walkable: &mut dyn FnMut(&WorldState, u16, u16) -> bool,
) -> Result<NavMapCoverage, Vec<String>> {
    verify_navmap_gate_abstracted_with(prog, max_states, DEFAULT_MAX_GATE_CONFIGS, &[], walkable)
}

/// Explores every reachable state and compares the spec's open adjacency against `walkable`
/// (the real engine navmesh) in both directions. Fails closed on truncation.
pub fn verify_navmap_reachable_with(
    prog: &CompiledProgram,
    max_states: usize,
    walkable: &mut dyn FnMut(&WorldState, u16, u16) -> bool,
) -> Result<NavMapCoverage, Vec<String>> {
    let ex = Exploration::explore(prog, max_states);
    if ex.is_truncated() {
        return Err(vec![format!(
            "NavMap verification is fail-closed: exploration hit max_states = {max_states} before covering every reachable state"
        )]);
    }
    let n = prog.regions.len().min(MAX_BITSET_BITS);
    let mut errors = Vec::new();
    let mut seen: HashSet<(StateVars, bool, Vec<BitSet256>)> = HashSet::new();
    let mut open_closed = vec![[0usize; 2]; n * n];
    // (from, to, is_bypass) -> (first witness state, configuration count)
    let mut mismatches: BTreeMap<(u16, u16, bool), (usize, usize)> = BTreeMap::new();
    let mut configurations_checked = 0usize;
    let mut edge_queries = 0usize;

    ex.for_each_state(|sid, st| {
        let adj = match jaquay_ir::open_nav_adjacency(prog, st) {
            Ok(a) => a,
            Err(v) => {
                errors.push(format!(
                    "NavMap guard evaluation failed in reachable state #{sid} ({}): {v:?}",
                    prog.format_state(st)
                ));
                return;
            }
        };
        if !seen.insert((st.vars.clone(), st.dialogue.is_some(), adj.clone())) {
            return;
        }
        configurations_checked += 1;
        for from in 0..n {
            for to in 0..n {
                if from == to {
                    continue;
                }
                let spec_open = adj[from].contains(to as u32);
                let engine_open = walkable(st, from as u16, to as u16);
                edge_queries += 1;
                open_closed[from * n + to][usize::from(!spec_open)] += 1;
                if spec_open != engine_open {
                    let e = mismatches
                        .entry((from as u16, to as u16, !spec_open))
                        .or_insert((sid, 0));
                    e.1 += 1;
                }
            }
        }
    });

    for ((from, to, bypass), (sid, count)) in &mismatches {
        let (a, b) = (&prog.regions[*from as usize], &prog.regions[*to as usize]);
        let witness = format!(
            "{count} reachable configuration(s); first witness state #{sid} ({}) reached via: {}",
            prog.format_state(ex.state(*sid)),
            ex.trace_to(prog, *sid)
        );
        if *bypass {
            errors.push(format!(
                "NavMap bypass: spec expects {a} -> {b} CLOSED, but engine navmesh allows walking through! [{witness}]"
            ));
        } else {
            errors.push(format!(
                "NavMap mismatch: spec expects {a} -> {b} OPEN, but engine navmesh is blocked [{witness}]"
            ));
        }
    }

    if !errors.is_empty() {
        return Err(errors);
    }
    let mut open_pairs = Vec::new();
    let mut gated_pairs = Vec::new();
    for from in 0..n {
        for to in 0..n {
            let [open, closed] = open_closed[from * n + to];
            if open > 0 {
                open_pairs.push((from as u16, to as u16));
                if closed > 0 {
                    gated_pairs.push((from as u16, to as u16));
                }
            }
        }
    }
    Ok(NavMapCoverage {
        states_explored: ex.state_count(),
        configurations_checked,
        edge_queries,
        open_pairs,
        gated_pairs,
        mode: NavMapVerificationMode::ExplicitReachableBfs,
    })
}
