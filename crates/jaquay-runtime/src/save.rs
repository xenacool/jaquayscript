//! Deterministic checksummed SaveState serialization, typed JSON codecs, and fail-closed state validation.

use jaquay_ir::{
    BitSet256, CheckLockState, CompiledProgram, DialogueCursor, DialogueInstr, EvalCtx,
    IrInlineCheckKind, IrProperty, IrType, MAX_BITSET_BITS, RuntimeError, StateVars, Value,
    WorldState,
};
use jaquay_kernel::v1;
use serde_json::{Map, Value as Json};

/// Save-file format tag. Bumped whenever the on-disk layout changes.
pub const SAVE_FORMAT: &str = "jaquay-save/v1";

/// Default fail-closed exploration cap used by the exhaustive verifiers.
pub const DEFAULT_MAX_STATES: usize = 100_000;


const SAVE_KEYS: [&str; 8] = [
    "checksum",
    "dialogue",
    "format",
    "once_choices",
    "program",
    "vars",
    "visit_counts",
    "visited",
];
const SAVE_KEYS_WITH_CHECKS: [&str; 9] = [
    "check_locks",
    "checksum",
    "dialogue",
    "format",
    "once_choices",
    "program",
    "vars",
    "visit_counts",
    "visited",
];
const CURSOR_KEYS: [&str; 7] = [
    "detour_stack",
    "entry_measure",
    "entry_node",
    "entry_vars",
    "node",
    "pc",
    "saved_measures",
];
const DETOUR_SLOT_SHIFTS: [u32; 4] = [4, 19, 34, 49];

// ---------------------------------------------------------------------------------------------
// Hashing / fingerprints
// ---------------------------------------------------------------------------------------------

/// 64-bit FNV-1a hash (deterministic across platforms and runs).
pub fn fnv1a64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Stable fingerprint of a compiled program. Saves are bound to the exact program that wrote
/// them, so a save from an older/newer build of the game is rejected instead of misinterpreted.
///
/// Strips non-semantic diagnostic metadata (`source_file`, `line`) before hashing so relative vs.
/// absolute paths, cross-machine checkouts, and comment-only line shifts yield identical hashes.
pub fn program_fingerprint(prog: &CompiledProgram) -> String {
    let canonical = prog.canonical_for_fingerprint();
    let json = serde_json::to_string(&canonical).unwrap_or_default();
    format!("fnv1a64:{:016x}", fnv1a64(json.as_bytes()))
}

fn body_checksum(body: &Map<String, Json>) -> String {
    let canonical = serde_json::to_string(&Json::Object(body.clone())).unwrap_or_default();
    format!("fnv1a64:{:016x}", fnv1a64(canonical.as_bytes()))
}

// ---------------------------------------------------------------------------------------------
// Typed value <-> JSON
// ---------------------------------------------------------------------------------------------

fn mask_for(n: usize) -> BitSet256 {
    BitSet256::full_up_to(n)
}

fn enum_variants(prog: &CompiledProgram, eid: u16) -> Result<&[String], String> {
    prog.enums
        .get(eid as usize)
        .map(|e| e.variants.as_slice())
        .ok_or_else(|| format!("unknown enum id {eid}"))
}

fn variant_index(variants: &[String], name: &str, what: &str) -> Result<u16, String> {
    variants
        .iter()
        .position(|v| v == name)
        .map(|i| i as u16)
        .ok_or_else(|| format!("{what}: '{name}' is not a valid variant (expected one of: {})", variants.join(", ")))
}

/// Encodes a typed runtime value as canonical JSON, failing closed if the value does not inhabit
/// its declared type (wrong variant, out-of-range int, invalid region/enum id, stray set bits).
pub fn value_to_json(prog: &CompiledProgram, ty: &IrType, v: Value, what: &str) -> Result<Json, String> {
    match (ty, v) {
        (IrType::Bool, Value::Bool(b)) => Ok(Json::Bool(b)),
        (IrType::IntRange { lo, hi }, Value::Int(n)) => {
            if v1::in_bounds(n, *lo, *hi) {
                Ok(Json::from(n))
            } else {
                Err(format!("{what}: {n} is outside int[{lo}..{hi}]"))
            }
        }
        (IrType::Region, Value::Region(r)) => prog
            .regions
            .get(r as usize)
            .map(|name| Json::String(name.clone()))
            .ok_or_else(|| format!("{what}: invalid region id {r}")),
        (IrType::Enum(eid), Value::Enum(x)) => {
            let variants = enum_variants(prog, *eid)?;
            variants
                .get(x as usize)
                .map(|name| Json::String(name.clone()))
                .ok_or_else(|| format!("{what}: invalid enum variant id {x}"))
        }
        (IrType::RegionSet, Value::Set(mask)) => {
            if !mask.is_subset_of(mask_for(prog.regions.len())) {
                return Err(format!(
                    "{what}: region set bitmask {mask:#x} has bits outside its {}-region domain",
                    prog.regions.len()
                ));
            }
            Ok(Json::Array(
                prog.regions
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask.contains(*i as u32))
                    .map(|(_, name)| Json::String(name.clone()))
                    .collect(),
            ))
        }
        (IrType::Set(eid), Value::Set(mask)) => {
            let variants = enum_variants(prog, *eid)?;
            if !mask.is_subset_of(mask_for(variants.len())) {
                return Err(format!(
                    "{what}: set bitmask {mask:#x} has bits outside its {}-variant domain",
                    variants.len()
                ));
            }
            Ok(Json::Array(
                variants
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask.contains(*i as u32))
                    .map(|(_, name)| Json::String(name.clone()))
                    .collect(),
            ))
        }
        (IrType::Map { key, value }, Value::Map(packed)) => {
            let keys = enum_variants(prog, *key)?;
            let mut m = Map::new();
            let mut repacked = 0u64;
            for (k, kname) in keys.iter().enumerate() {
                let entry = prog.map_get(value, packed, k as u16);
                let j = value_to_json(prog, value, entry, &format!("{what}[{kname}]"))?;
                repacked = prog
                    .map_set(value, repacked, k as u16, entry)
                    .ok_or_else(|| format!("{what}[{kname}]: entry {entry:?} outside its domain"))?;
                m.insert(kname.clone(), j);
            }
            if repacked != packed {
                return Err(format!("{what}: packed map {packed:#x} is not canonical (stray bits)"));
            }
            Ok(Json::Object(m))
        }
        (IrType::List { elem, max_len }, Value::List { len, elems }) => {
            if len > *max_len || (len as usize) > jaquay_ir::MAX_LIST_LEN {
                return Err(format!(
                    "{what}: list length {len} exceeds capacity {max_len}"
                ));
            }
            for &trailing in &elems[(len as usize)..jaquay_ir::MAX_LIST_LEN] {
                if trailing != 0 {
                    return Err(format!(
                        "{what}: list has non-canonical trailing slot {trailing}"
                    ));
                }
            }
            let mut out = Vec::with_capacity(len as usize);
            for (i, &raw) in elems[..(len as usize)].iter().enumerate() {
                let v = prog.list_decode_elem(elem, raw);
                let j = value_to_json(prog, elem, v, &format!("{what}[{i}]"))?;
                let re = prog
                    .list_encode_elem(elem, v)
                    .ok_or_else(|| format!("{what}[{i}]: element {v:?} outside its domain"))?;
                if re != raw {
                    return Err(format!(
                        "{what}[{i}]: list element slot {raw} is not canonical"
                    ));
                }
                out.push(j);
            }
            Ok(Json::Array(out))
        }
        (ty, v) => Err(format!("{what}: value {v:?} does not inhabit type {ty:?}")),
    }
}

/// Decodes a typed value from JSON, rejecting anything that does not inhabit `ty`.
pub fn value_from_json(prog: &CompiledProgram, ty: &IrType, j: &Json, what: &str) -> Result<Value, String> {
    match ty {
        IrType::Bool => j
            .as_bool()
            .map(Value::Bool)
            .ok_or_else(|| format!("{what}: expected a boolean, found {j}")),
        IrType::IntRange { lo, hi } => {
            let n = j
                .as_i64()
                .ok_or_else(|| format!("{what}: expected an integer, found {j}"))?;
            if !v1::in_bounds(n, *lo, *hi) {
                return Err(format!("{what}: {n} is outside int[{lo}..{hi}]"));
            }
            Ok(Value::Int(n))
        }
        IrType::Region => {
            let name = j
                .as_str()
                .ok_or_else(|| format!("{what}: expected a region name, found {j}"))?;
            prog.regions
                .iter()
                .position(|r| r == name)
                .map(|i| Value::Region(i as u16))
                .ok_or_else(|| format!("{what}: '{name}' is not a declared region"))
        }
        IrType::Enum(eid) => {
            let name = j
                .as_str()
                .ok_or_else(|| format!("{what}: expected an enum variant name, found {j}"))?;
            Ok(Value::Enum(variant_index(enum_variants(prog, *eid)?, name, what)?))
        }
        IrType::RegionSet => {
            let items = j
                .as_array()
                .ok_or_else(|| format!("{what}: expected an array of region names, found {j}"))?;
            let mut mask = BitSet256::EMPTY;
            for item in items {
                let name = item
                    .as_str()
                    .ok_or_else(|| format!("{what}: region set element must be a region name, found {item}"))?;
                let idx = prog
                    .regions
                    .iter()
                    .position(|r| r == name)
                    .ok_or_else(|| format!("{what}: '{name}' is not a declared region"))?;
                mask.set(idx as u32);
            }
            Ok(Value::Set(mask))
        }
        IrType::Set(eid) => {
            let variants = enum_variants(prog, *eid)?;
            let items = j
                .as_array()
                .ok_or_else(|| format!("{what}: expected an array of variant names, found {j}"))?;
            let mut mask = BitSet256::EMPTY;
            for item in items {
                let name = item
                    .as_str()
                    .ok_or_else(|| format!("{what}: set element must be a variant name, found {item}"))?;
                let idx = variant_index(variants, name, what)?;
                if mask.contains(idx as u32) {
                    return Err(format!("{what}: duplicate set element '{name}'"));
                }
                mask.set(idx as u32);
            }
            Ok(Value::Set(mask))
        }
        IrType::Map { key, value } => {
            let keys = enum_variants(prog, *key)?;
            let obj = j
                .as_object()
                .ok_or_else(|| format!("{what}: expected an object mapping every {} key", keys.len()))?;
            if let Some(unknown) = obj.keys().find(|k| !keys.contains(k)) {
                return Err(format!("{what}: '{unknown}' is not a valid map key"));
            }
            let mut packed = 0u64;
            for (k, kname) in keys.iter().enumerate() {
                let field = obj
                    .get(kname)
                    .ok_or_else(|| format!("{what}: total map is missing key '{kname}'"))?;
                let entry = value_from_json(prog, value, field, &format!("{what}[{kname}]"))?;
                packed = prog
                    .map_set(value, packed, k as u16, entry)
                    .ok_or_else(|| format!("{what}[{kname}]: entry outside its domain"))?;
            }
            Ok(Value::Map(packed))
        }
        IrType::List { elem, max_len } => {
            let items = j
                .as_array()
                .ok_or_else(|| format!("{what}: expected a JSON array, found {j}"))?;
            if items.len() > (*max_len as usize).min(jaquay_ir::MAX_LIST_LEN) {
                return Err(format!(
                    "{what}: list length {} exceeds declared capacity {max_len}",
                    items.len()
                ));
            }
            let mut elems = [0u16; jaquay_ir::MAX_LIST_LEN];
            for (i, item) in items.iter().enumerate() {
                let v = value_from_json(prog, elem, item, &format!("{what}[{i}]"))?;
                elems[i] = prog
                    .list_encode_elem(elem, v)
                    .ok_or_else(|| format!("{what}[{i}]: element outside its domain"))?;
            }
            Ok(Value::List {
                len: items.len() as u8,
                elems,
            })
        }
    }
}

fn vars_to_json(prog: &CompiledProgram, vals: &[Value], what: &str) -> Result<Json, String> {
    if vals.len() != prog.vars.len() {
        return Err(format!(
            "{what}: expected {} state variables, found {}",
            prog.vars.len(),
            vals.len()
        ));
    }
    let mut m = Map::new();
    for (var, val) in prog.vars.iter().zip(vals) {
        let j = value_to_json(prog, &var.ty, *val, &format!("{what}.{}", var.name))?;
        m.insert(var.name.clone(), j);
    }
    Ok(Json::Object(m))
}

fn vars_from_json(prog: &CompiledProgram, j: &Json, what: &str) -> Result<StateVars, String> {
    let obj = j
        .as_object()
        .ok_or_else(|| format!("{what}: expected an object of state variables"))?;
    if obj.len() != prog.vars.len() {
        return Err(format!(
            "{what}: expected exactly {} state variables, found {}",
            prog.vars.len(),
            obj.len()
        ));
    }
    if let Some(unknown) = obj.keys().find(|k| !prog.vars.iter().any(|v| &v.name == *k)) {
        return Err(format!("{what}: unknown state variable '{unknown}'"));
    }
    let vec = prog
        .vars
        .iter()
        .map(|var| {
            let field = obj
                .get(&var.name)
                .ok_or_else(|| format!("{what}: missing state variable '{}'", var.name))?;
            value_from_json(prog, &var.ty, field, &format!("{what}.{}", var.name))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(StateVars::from_vec(vec))
}

fn validate_vars(prog: &CompiledProgram, vals: &[Value], what: &str) -> Result<(), String> {
    vars_to_json(prog, vals, what).map(|_| ())
}

// ---------------------------------------------------------------------------------------------
// Dialogue detour stack (packed 4-slot kernel representation)
// ---------------------------------------------------------------------------------------------

/// Decodes a packed detour stack into `(node_id, return_pc)` frames, bottom to top.
pub fn detour_frames(stack: u64) -> Vec<(u16, u16)> {
    let depth = v1::detour_depth(stack).min(v1::MAX_DETOUR_DEPTH) as usize;
    DETOUR_SLOT_SHIFTS[..depth]
        .iter()
        .map(|&shift| jaquay_kernel::decode_ret_addr((stack >> shift) & v1::RET_ADDR_MASK))
        .collect()
}

/// Re-packs frames through the verified kernel push, yielding the unique canonical encoding.
pub fn pack_detour_frames(frames: &[(u16, u16)]) -> Result<u64, String> {
    let mut stack = 0u64;
    for &(node, pc) in frames {
        if !v1::detour_can_push(stack) {
            return Err(format!(
                "detour stack deeper than the static bound {}",
                v1::MAX_DETOUR_DEPTH
            ));
        }
        let addr = jaquay_kernel::encode_ret_addr(node, pc)
            .ok_or_else(|| format!("detour frame (node {node}, pc {pc}) does not fit a 15-bit return address"))?;
        stack = v1::detour_push_packed(stack, addr);
    }
    Ok(stack)
}

fn node_title(prog: &CompiledProgram, id: u16) -> Result<&str, String> {
    prog.nodes
        .get(id as usize)
        .map(|n| n.title.as_str())
        .ok_or_else(|| format!("invalid dialogue node id {id}"))
}

fn node_id(prog: &CompiledProgram, j: &Json, what: &str) -> Result<u16, String> {
    let title = j
        .as_str()
        .ok_or_else(|| format!("{what}: expected a dialogue node title, found {j}"))?;
    prog.nodes
        .iter()
        .position(|n| n.title == title)
        .map(|i| i as u16)
        .ok_or_else(|| format!("{what}: '{title}' is not a declared dialogue node"))
}

fn small_uint(j: &Json, what: &str) -> Result<u16, String> {
    j.as_u64()
        .filter(|n| *n <= u16::MAX as u64)
        .map(|n| n as u16)
        .ok_or_else(|| format!("{what}: expected a small non-negative integer, found {j}"))
}

// ---------------------------------------------------------------------------------------------
// State validation (fail-closed)
// ---------------------------------------------------------------------------------------------

/// Structural validation of a `WorldState` against `prog`: variable count and types, int
/// bounds, region/enum ids, visited/once bitsets, and a canonical, well-formed dialogue cursor
/// (paused at a `Choice`, every detour frame returning to a real `<<detour>>` site).
pub fn validate_state_structure(prog: &CompiledProgram, state: &WorldState) -> Result<(), RuntimeError> {
    validate_state_structure_inner(prog, state).map_err(RuntimeError::StateValidation)
}

fn validate_state_structure_inner(prog: &CompiledProgram, state: &WorldState) -> Result<(), String> {
    validate_vars(prog, &state.vars, "vars")?;
    if !state.visited_nodes.is_subset_of(mask_for(prog.nodes.len())) {
        return Err(format!(
            "visited: bitmask {:#x} references nodes beyond the {} declared dialogue nodes",
            state.visited_nodes,
            prog.nodes.len()
        ));
    }
    if !state
        .once_choices
        .is_subset_of(mask_for(prog.once_choice_count as usize))
    {
        return Err(format!(
            "once_choices: bitmask {:#x} references options beyond the {} <<once>> choices",
            state.once_choices, prog.once_choice_count
        ));
    }
    if state.visit_counts.len() != prog.nodes.len() {
        return Err(format!(
            "visit_counts: expected {} counters, found {}",
            prog.nodes.len(),
            state.visit_counts.len()
        ));
    }
    if state.check_locks.len() != prog.inline_checks.len() {
        return Err(format!(
            "check_locks: expected {} entries, found {}",
            prog.inline_checks.len(),
            state.check_locks.len()
        ));
    }
    for (chk, lock) in prog.inline_checks.iter().zip(&state.check_locks) {
        match (&chk.kind, lock) {
            (IrInlineCheckKind::Passive, CheckLockState::Open) => {}
            (IrInlineCheckKind::Passive, other) => {
                return Err(format!(
                    "check_locks: passive check '{}' cannot have lock state {other:?}",
                    chk.name
                ));
            }
            (
                IrInlineCheckKind::Red,
                CheckLockState::Open | CheckLockState::Passed | CheckLockState::LockedPermanent,
            ) => {}
            (IrInlineCheckKind::Red, other) => {
                return Err(format!(
                    "check_locks: red check '{}' cannot have lock state {other:?}",
                    chk.name
                ));
            }
            (
                IrInlineCheckKind::White {
                    reopen_triggers, ..
                },
                CheckLockState::Open | CheckLockState::Passed,
            ) => {
                let _ = reopen_triggers;
            }
            (
                IrInlineCheckKind::White {
                    reopen_triggers, ..
                },
                CheckLockState::LockedAtWatermark(_),
            ) if reopen_triggers.is_empty() => {}
            (
                IrInlineCheckKind::White {
                    reopen_triggers, ..
                },
                CheckLockState::LockedWithTriggers { int_snaps, .. },
            ) if !reopen_triggers.is_empty() => {
                let expected_ints = reopen_triggers
                    .iter()
                    .filter(|t| matches!(t, jaquay_ir::IrReopenTrigger::Int(_)))
                    .count();
                if int_snaps.len() != expected_ints {
                    return Err(format!(
                        "check_locks: white check '{}' expects {expected_ints} int_snaps, got {}",
                        chk.name,
                        int_snaps.len()
                    ));
                }
            }
            (IrInlineCheckKind::White { .. }, other) => {
                return Err(format!(
                    "check_locks: white check '{}' cannot have lock state {other:?}",
                    chk.name
                ));
            }
        }
    }
    for (node, &count) in prog.nodes.iter().zip(&state.visit_counts) {
        if !node.tracks_visited && state.visited_nodes.contains(node.id as u32) {
            return Err(format!(
                "visited_nodes: '{}' is not visit-tracked (COI-pruned) but is marked visited",
                node.title
            ));
        }
        if count > 0 && !node.counts_visits {
            return Err(format!(
                "visit_counts: '{}' is not visit-counted but has count {count}",
                node.title
            ));
        }
        if count > 0
            && node.tracks_visited
            && !state.visited_nodes.contains(node.id as u32)
        {
            return Err(format!(
                "visit_counts: '{}' has count {count} but is not marked visited",
                node.title
            ));
        }
    }
    let Some(d) = &state.dialogue else {
        return Ok(());
    };
    let node = prog
        .nodes
        .get(d.node_id as usize)
        .ok_or_else(|| format!("dialogue.node: invalid node id {}", d.node_id))?;
    if !matches!(node.instrs.get(d.pc as usize), Some(DialogueInstr::Choice { .. })) {
        return Err(format!(
            "dialogue.pc: node '{}' pc {} is not a choice point (dialogue can only pause at choices)",
            node.title, d.pc
        ));
    }
    let visited = |id: u16| state.visited_nodes.contains(id as u32);
    if node.tracks_visited && !visited(d.node_id) {
        return Err(format!("dialogue.node: '{}' is active but not marked visited", node.title));
    }
    let entry = prog
        .nodes
        .get(d.entry_node as usize)
        .ok_or_else(|| format!("dialogue.entry_node: invalid node id {}", d.entry_node))?;
    if entry.location.is_none() {
        return Err(format!(
            "dialogue.entry_node: '{}' has no location and cannot start a conversation",
            entry.title
        ));
    }
    if entry.tracks_visited && !visited(d.entry_node) {
        return Err(format!("dialogue.entry_node: '{}' is not marked visited", entry.title));
    }
    validate_vars(prog, &d.entry_vars, "dialogue.entry_vars")?;
    if v1::detour_depth(d.detour_stack) > v1::MAX_DETOUR_DEPTH {
        return Err(format!(
            "dialogue.detour_stack: depth {} exceeds the static bound {}",
            v1::detour_depth(d.detour_stack),
            v1::MAX_DETOUR_DEPTH
        ));
    }
    let frames = detour_frames(d.detour_stack);
    if pack_detour_frames(&frames)? != d.detour_stack {
        return Err(format!(
            "dialogue.detour_stack: {:#x} is not canonically packed (stray bits in unused slots)",
            d.detour_stack
        ));
    }
    if d.saved_measures.len() != frames.len() {
        return Err(format!(
            "dialogue.saved_measures: expected one entry per detour frame ({}), found {}",
            frames.len(),
            d.saved_measures.len()
        ));
    }
    if node.decreases.is_none() && d.entry_measure.is_some() {
        return Err(format!(
            "dialogue.entry_measure: '{}' declares no `decreases` measure",
            node.title
        ));
    }
    for (depth, (&(fnode, _), saved)) in frames.iter().zip(&d.saved_measures).enumerate() {
        let has_measure = prog.nodes.get(fnode as usize).is_some_and(|n| n.decreases.is_some());
        if saved.is_some() && !has_measure {
            return Err(format!(
                "dialogue.saved_measures[{depth}]: caller node declares no `decreases` measure"
            ));
        }
    }
    for (depth, &(fnode, fpc)) in frames.iter().enumerate() {
        let caller = prog
            .nodes
            .get(fnode as usize)
            .ok_or_else(|| format!("dialogue.detour_stack[{depth}]: invalid node id {fnode}"))?;
        let is_detour_site = caller.instrs.iter().any(
            |i| matches!(i, DialogueInstr::DetourNode { return_pc, .. } if *return_pc == fpc),
        );
        if !is_detour_site {
            return Err(format!(
                "dialogue.detour_stack[{depth}]: '{}' pc {fpc} is not the return point of any <<detour>>",
                caller.title
            ));
        }
        if caller.tracks_visited && !visited(fnode) {
            return Err(format!(
                "dialogue.detour_stack[{depth}]: caller '{}' is not marked visited",
                caller.title
            ));
        }
    }
    Ok(())
}

/// Evaluates every declared `invariant` on `state` (a save violating a proved invariant cannot
/// have been produced by the verified game and is rejected).
pub fn check_declared_invariants(prog: &CompiledProgram, state: &WorldState) -> Result<(), RuntimeError> {
    for prop in &prog.properties {
        if let IrProperty::Invariant { name, expr } = prop {
            match jaquay_ir::eval_bool(expr, EvalCtx::new(prog, state)) {
                Ok(true) => {}
                Ok(false) => {
                    return Err(RuntimeError::StateValidation(format!(
                        "state violates declared invariant '{name}'"
                    )));
                }
                Err(v) => {
                    return Err(RuntimeError::StateValidation(format!(
                        "invariant '{name}' cannot be evaluated: {v:?}"
                    )));
                }
            }
        }
    }
    Ok(())
}

/// Full validation: structure + declared invariants.
pub fn validate_state(prog: &CompiledProgram, state: &WorldState) -> Result<(), RuntimeError> {
    validate_state_structure(prog, state)?;
    check_declared_invariants(prog, state)
}

// ---------------------------------------------------------------------------------------------
// Deterministic SaveState serialization + fail-closed load
// ---------------------------------------------------------------------------------------------

fn encode_body(prog: &CompiledProgram, state: &WorldState) -> Result<Map<String, Json>, RuntimeError> {
    validate_state_structure(prog, state)?;
    let mut body = Map::new();
    body.insert("format".into(), Json::String(SAVE_FORMAT.into()));
    body.insert("program".into(), Json::String(program_fingerprint(prog)));
    body.insert(
        "vars".into(),
        vars_to_json(prog, &state.vars, "vars").map_err(RuntimeError::InvalidSave)?,
    );
    let visited: Vec<Json> = prog
        .nodes
        .iter()
        .filter(|n| state.visited_nodes.contains(n.id as u32))
        .map(|n| Json::String(n.title.clone()))
        .collect();
    body.insert("visited".into(), Json::Array(visited));
    let once: Vec<Json> = (0..prog.once_choice_count.min(MAX_BITSET_BITS as u32))
        .filter(|bit| state.once_choices.contains(*bit))
        .map(Json::from)
        .collect();
    body.insert("once_choices".into(), Json::Array(once));
    let mut counts = Map::new();
    for (node, &count) in prog.nodes.iter().zip(&state.visit_counts) {
        if node.counts_visits {
            counts.insert(node.title.clone(), Json::from(count));
        }
    }
    body.insert("visit_counts".into(), Json::Object(counts));
    let measure_json = |m: &Option<i64>| m.map(Json::from).unwrap_or(Json::Null);
    let dialogue = match &state.dialogue {
        None => Json::Null,
        Some(d) => {
            let mut c = Map::new();
            c.insert(
                "node".into(),
                Json::String(node_title(prog, d.node_id).map_err(RuntimeError::InvalidSave)?.into()),
            );
            c.insert("pc".into(), Json::from(d.pc));
            c.insert(
                "entry_node".into(),
                Json::String(node_title(prog, d.entry_node).map_err(RuntimeError::InvalidSave)?.into()),
            );
            c.insert(
                "entry_vars".into(),
                vars_to_json(prog, &d.entry_vars, "dialogue.entry_vars")
                    .map_err(RuntimeError::InvalidSave)?,
            );
            let mut frames = Vec::new();
            for (n, pc) in detour_frames(d.detour_stack) {
                let mut f = Map::new();
                f.insert(
                    "node".into(),
                    Json::String(node_title(prog, n).map_err(RuntimeError::InvalidSave)?.into()),
                );
                f.insert("pc".into(), Json::from(pc));
                frames.push(Json::Object(f));
            }
            c.insert("detour_stack".into(), Json::Array(frames));
            c.insert("entry_measure".into(), measure_json(&d.entry_measure));
            c.insert(
                "saved_measures".into(),
                Json::Array(d.saved_measures.iter().map(measure_json).collect()),
            );
            Json::Object(c)
        }
    };
    body.insert("dialogue".into(), dialogue);
    if !prog.inline_checks.is_empty() {
        let mut locks = Map::new();
        for (chk, lock) in prog.inline_checks.iter().zip(&state.check_locks) {
            let val = match lock {
                CheckLockState::Open => Json::String("open".into()),
                CheckLockState::Passed => Json::String("passed".into()),
                CheckLockState::LockedPermanent => Json::String("locked".into()),
                CheckLockState::LockedAtWatermark(wm) => {
                    let mut m = Map::new();
                    m.insert("locked_at".into(), Json::from(*wm));
                    Json::Object(m)
                }
                CheckLockState::LockedWithTriggers {
                    watermark,
                    bool_mask,
                    int_snaps,
                } => {
                    let mut m = Map::new();
                    m.insert("locked_at".into(), Json::from(*watermark));
                    m.insert("bool_mask".into(), Json::from(*bool_mask));
                    if !int_snaps.is_empty() {
                        m.insert(
                            "int_snaps".into(),
                            Json::Array(int_snaps.iter().map(|&n| Json::from(n)).collect()),
                        );
                    }
                    Json::Object(m)
                }
            };
            locks.insert(chk.name.clone(), val);
        }
        body.insert("check_locks".into(), Json::Object(locks));
    }
    Ok(body)
}

/// Deterministic, checksummed save. Identical states always produce byte-identical output.
pub fn try_save_state_json(prog: &CompiledProgram, state: &WorldState) -> Result<String, RuntimeError> {
    let mut body = encode_body(prog, state)?;
    let checksum = body_checksum(&body);
    body.insert("checksum".into(), Json::String(checksum));
    serde_json::to_string_pretty(&Json::Object(body))
        .map_err(|e| RuntimeError::InvalidSave(e.to_string()))
}

/// Infallible save for states produced by the verified runtime (which are always well-formed).
pub fn save_state_json(prog: &CompiledProgram, state: &WorldState) -> String {
    try_save_state_json(prog, state).expect("runtime WorldState is always well-formed")
}

fn exact_keys(obj: &Map<String, Json>, keys: &[&str], what: &str) -> Result<(), String> {
    if let Some(k) = obj.keys().find(|k| !keys.contains(&k.as_str())) {
        return Err(format!("{what}: unknown field '{k}'"));
    }
    if let Some(k) = keys.iter().find(|k| !obj.contains_key(**k)) {
        return Err(format!("{what}: missing field '{k}'"));
    }
    Ok(())
}

/// Fail-closed load: parses, type-checks, and semantically validates a save, then verifies its
/// checksum against the canonical re-encoding. Any corruption or tampering is an `Err`; the
/// caller's state is never partially updated.
pub fn load_state_json(prog: &CompiledProgram, json: &str) -> Result<WorldState, RuntimeError> {
    let (state, claimed_checksum) =
        parse_save_json_inner(prog, json).map_err(RuntimeError::InvalidSave)?;
    validate_state(prog, &state)?;
    let expected = body_checksum(&encode_body(prog, &state)?);
    if claimed_checksum.as_deref() != Some(expected.as_str()) {
        return Err(RuntimeError::InvalidSave(
            "save: checksum mismatch — the file was corrupted or tampered with".into(),
        ));
    }
    Ok(state)
}

fn parse_save_json_inner(
    prog: &CompiledProgram,
    json: &str,
) -> Result<(WorldState, Option<String>), String> {
    let root: Json = serde_json::from_str(json)
        .map_err(|e| format!("corrupted save: not valid JSON ({e})"))?;
    let obj = root
        .as_object()
        .ok_or_else(|| "corrupted save: top-level value must be a JSON object".to_string())?;
    let expected_keys: &[&str] = if prog.inline_checks.is_empty() {
        &SAVE_KEYS
    } else {
        &SAVE_KEYS_WITH_CHECKS
    };
    exact_keys(obj, expected_keys, "save")?;
    if obj["format"].as_str() != Some(SAVE_FORMAT) {
        return Err(format!(
            "save: unsupported format {} (expected \"{SAVE_FORMAT}\")",
            obj["format"]
        ));
    }
    let expected_fp = program_fingerprint(prog);
    if obj["program"].as_str() != Some(expected_fp.as_str()) {
        return Err(format!(
            "save: written by a different JaquayScript program ({} != {expected_fp})",
            obj["program"]
        ));
    }

    let vars = vars_from_json(prog, &obj["vars"], "vars")?;

    let mut visited_nodes = BitSet256::EMPTY;
    let visited = obj["visited"]
        .as_array()
        .ok_or_else(|| "visited: expected an array of dialogue node titles".to_string())?;
    for item in visited {
        let id = node_id(prog, item, "visited")?;
        if (id as usize) >= MAX_BITSET_BITS || visited_nodes.contains(id as u32) {
            return Err(format!("visited: duplicate or untrackable node {item}"));
        }
        visited_nodes.set(id as u32);
    }

    let mut once_choices = BitSet256::EMPTY;
    let once = obj["once_choices"]
        .as_array()
        .ok_or_else(|| "once_choices: expected an array of option indices".to_string())?;
    let mut last: Option<u64> = None;
    for item in once {
        let bit = item
            .as_u64()
            .ok_or_else(|| format!("once_choices: expected a non-negative integer, found {item}"))?;
        if bit >= prog.once_choice_count as u64 || bit >= MAX_BITSET_BITS as u64 {
            return Err(format!(
                "once_choices: index {bit} is outside the {} <<once>> options",
                prog.once_choice_count
            ));
        }
        if last.is_some_and(|l| l >= bit) {
            return Err("once_choices: indices must be strictly increasing (canonical form)".into());
        }
        last = Some(bit);
        once_choices.set(bit as u32);
    }

    let mut visit_counts = vec![0u8; prog.nodes.len()];
    let counts = obj["visit_counts"]
        .as_object()
        .ok_or_else(|| "visit_counts: expected an object of node -> count".to_string())?;
    for node in prog.nodes.iter().filter(|n| n.counts_visits) {
        let c = counts
            .get(&node.title)
            .ok_or_else(|| format!("visit_counts: missing counter for '{}'", node.title))?;
        let n = c
            .as_u64()
            .filter(|n| *n <= u8::MAX as u64)
            .ok_or_else(|| format!("visit_counts['{}']: expected an integer in 0..=255, found {c}", node.title))?;
        visit_counts[node.id as usize] = n as u8;
    }
    if let Some(extra) = counts
        .keys()
        .find(|k| !prog.nodes.iter().any(|n| n.counts_visits && &n.title == *k))
    {
        return Err(format!("visit_counts: '{extra}' is not a visit-counted dialogue node"));
    }

    let measure_from = |j: &Json, what: &str| -> Result<Option<i64>, String> {
        match j {
            Json::Null => Ok(None),
            other => other
                .as_i64()
                .map(Some)
                .ok_or_else(|| format!("{what}: expected null or an integer, found {other}")),
        }
    };

    let dialogue = match &obj["dialogue"] {
        Json::Null => None,
        Json::Object(c) => {
            exact_keys(c, &CURSOR_KEYS, "dialogue")?;
            let frames_json = c["detour_stack"]
                .as_array()
                .ok_or_else(|| "dialogue.detour_stack: expected an array of frames".to_string())?;
            if frames_json.len() as u64 > v1::MAX_DETOUR_DEPTH {
                return Err(format!(
                    "dialogue.detour_stack: {} frames exceed the static bound {}",
                    frames_json.len(),
                    v1::MAX_DETOUR_DEPTH
                ));
            }
            let mut frames = Vec::new();
            for (i, f) in frames_json.iter().enumerate() {
                let what = format!("dialogue.detour_stack[{i}]");
                let fo = f
                    .as_object()
                    .ok_or_else(|| format!("{what}: expected {{\"node\", \"pc\"}}"))?;
                exact_keys(fo, &["node", "pc"], &what)?;
                frames.push((node_id(prog, &fo["node"], &what)?, small_uint(&fo["pc"], &what)?));
            }
            let saved_measures = c["saved_measures"]
                .as_array()
                .ok_or_else(|| "dialogue.saved_measures: expected an array".to_string())?
                .iter()
                .enumerate()
                .map(|(i, m)| measure_from(m, &format!("dialogue.saved_measures[{i}]")))
                .collect::<Result<Vec<_>, _>>()?;
            Some(DialogueCursor {
                node_id: node_id(prog, &c["node"], "dialogue.node")?,
                pc: small_uint(&c["pc"], "dialogue.pc")?,
                detour_stack: pack_detour_frames(&frames)?,
                entry_node: node_id(prog, &c["entry_node"], "dialogue.entry_node")?,
                entry_vars: vars_from_json(prog, &c["entry_vars"], "dialogue.entry_vars")?,
                entry_measure: measure_from(&c["entry_measure"], "dialogue.entry_measure")?,
                saved_measures,
            })
        }
        other => return Err(format!("dialogue: expected null or a cursor object, found {other}")),
    };

    let mut check_locks = vec![CheckLockState::Open; prog.inline_checks.len()];
    if !prog.inline_checks.is_empty() {
        let locks_obj = obj["check_locks"]
            .as_object()
            .ok_or_else(|| "check_locks: expected an object of check_name -> lock state".to_string())?;
        for (idx, chk) in prog.inline_checks.iter().enumerate() {
            let raw = locks_obj
                .get(&chk.name)
                .ok_or_else(|| format!("check_locks: missing lock state for '{}'", chk.name))?;
            check_locks[idx] = match raw {
                Json::String(s) if s == "open" => CheckLockState::Open,
                Json::String(s) if s == "passed" => CheckLockState::Passed,
                Json::String(s) if s == "locked" => CheckLockState::LockedPermanent,
                Json::Object(m) => {
                    if m.contains_key("bool_mask") || m.contains_key("int_snaps") {
                        for k in m.keys() {
                            if k != "locked_at" && k != "bool_mask" && k != "int_snaps" {
                                return Err(format!(
                                    "check_locks['{}']: unexpected key '{k}'",
                                    chk.name
                                ));
                            }
                        }
                        let wm = m
                            .get("locked_at")
                            .and_then(|v| v.as_i64())
                            .ok_or_else(|| {
                                format!(
                                    "check_locks['{}'].locked_at: expected integer watermark",
                                    chk.name
                                )
                            })?;
                        let bool_mask = m
                            .get("bool_mask")
                            .and_then(|v| v.as_u64())
                            .ok_or_else(|| {
                                format!(
                                    "check_locks['{}'].bool_mask: expected unsigned integer bitmask",
                                    chk.name
                                )
                            })?;
                        let mut int_snaps = Vec::new();
                        if let Some(arr_v) = m.get("int_snaps") {
                            let arr = arr_v.as_array().ok_or_else(|| {
                                format!(
                                    "check_locks['{}'].int_snaps: expected array of integers",
                                    chk.name
                                )
                            })?;
                            for item in arr {
                                int_snaps.push(item.as_i64().ok_or_else(|| {
                                    format!(
                                        "check_locks['{}'].int_snaps: expected integer entry",
                                        chk.name
                                    )
                                })?);
                            }
                        }
                        CheckLockState::LockedWithTriggers {
                            watermark: wm,
                            bool_mask,
                            int_snaps,
                        }
                    } else {
                        exact_keys(m, &["locked_at"], &format!("check_locks['{}']", chk.name))?;
                        let wm = m["locked_at"].as_i64().ok_or_else(|| {
                            format!(
                                "check_locks['{}'].locked_at: expected integer watermark",
                                chk.name
                            )
                        })?;
                        CheckLockState::LockedAtWatermark(wm)
                    }
                }
                other => {
                    return Err(format!(
                        "check_locks['{}']: invalid lock value {other}",
                        chk.name
                    ));
                }
            };
        }
        if let Some(extra) = locks_obj
            .keys()
            .find(|k| !prog.inline_checks.iter().any(|c| &c.name == *k))
        {
            return Err(format!(
                "check_locks: '{extra}' is not a declared inline check"
            ));
        }
    }

    let mut state = prog.initial_state();
    state.vars = vars;
    state.visited_nodes = visited_nodes;
    state.once_choices = once_choices;
    state.dialogue = dialogue;
    state.visit_counts = visit_counts;
    state.check_locks = check_locks;
    let claimed_checksum = obj["checksum"].as_str().map(str::to_string);
    Ok((state, claimed_checksum))
}

/// Debug helper for designers hand-editing saves: recomputes the checksum of an edited save.
/// The result is still subject to every structural/semantic check in `load_state_json`.
pub fn reseal_save_json(json: &str) -> Result<String, RuntimeError> {
    let root: Json = serde_json::from_str(json)
        .map_err(|e| RuntimeError::InvalidSave(format!("not valid JSON ({e})")))?;
    let Json::Object(mut body) = root else {
        return Err(RuntimeError::InvalidSave(
            "top-level value must be a JSON object".into(),
        ));
    };
    body.remove("checksum");
    let checksum = body_checksum(&body);
    body.insert("checksum".into(), Json::String(checksum));
    serde_json::to_string_pretty(&Json::Object(body))
        .map_err(|e| RuntimeError::InvalidSave(e.to_string()))
}

