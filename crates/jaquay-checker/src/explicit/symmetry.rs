//! Exact orbit canonicalization for `symmetric enum` types (Hard-Core Invariant I-R4).
//!
//! Because `compile_program` statically forbids any symmetry-breaking variant reference,
//! every permutation `pi` in `S_n` over a `symmetric enum E` induces an exact bisimulation
//! (proved in `proofs/metatheory/JaquayMetatheory/Reduction.lean`).
//!
//! Canonicalization maps every reachable `WorldState` to a unique sorted representative in its
//! `S_n`-orbit, and records the applied permutation on each parent edge so counterexample traces
//! lift back to concrete unpermuted traces verified verbatim by `jaquay_ir::replay_trace`.

use jaquay_ir::{CompiledProgram, IrType, TransitionLabel, Value, WorldState};

/// Returns `true` if `prog` declares at least one `symmetric enum`.
pub fn has_symmetric_enums(prog: &CompiledProgram) -> bool {
    prog.enums.iter().any(|e| e.symmetric)
}

/// Permutation table mapping `old_vid -> new_vid` for one symmetric enum (`enum_id`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumPerm {
    pub enum_id: u16,
    /// `new_for_old[old_vid] = new_vid`
    pub new_for_old: Vec<u16>,
    /// `old_for_new[new_vid] = old_vid`
    pub old_for_new: Vec<u16>,
}

impl EnumPerm {
    pub fn identity(enum_id: u16, len: usize) -> Self {
        let id: Vec<u16> = (0..len as u16).collect();
        Self {
            enum_id,
            new_for_old: id.clone(),
            old_for_new: id,
        }
    }

    pub fn is_identity(&self) -> bool {
        self.new_for_old
            .iter()
            .enumerate()
            .all(|(i, &v)| v as usize == i)
    }

    /// Composes `self` followed by `other`: `x -> other(self(x))`.
    pub fn compose(&self, other: &EnumPerm) -> EnumPerm {
        debug_assert_eq!(self.enum_id, other.enum_id);
        let n = self.new_for_old.len();
        let mut new_for_old = vec![0u16; n];
        let mut old_for_new = vec![0u16; n];
        for (i, &mapped) in self.new_for_old.iter().enumerate() {
            let j = other.new_for_old[mapped as usize];
            new_for_old[i] = j;
            old_for_new[j as usize] = i as u16;
        }
        EnumPerm {
            enum_id: self.enum_id,
            new_for_old,
            old_for_new,
        }
    }

    pub fn inverse(&self) -> EnumPerm {
        EnumPerm {
            enum_id: self.enum_id,
            new_for_old: self.old_for_new.clone(),
            old_for_new: self.new_for_old.clone(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum ValueSortKey {
    Bool(bool),
    Int(i64),
    Enum(u16),
    Region(u16),
    Set([u64; 4]),
    Map(u64),
    List(u8, [u16; 16]),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum SigAtom {
    SetBit(bool),
    MapVal(ValueSortKey),
    ListPosMask(u16),
}

fn value_sort_key(v: Value) -> ValueSortKey {
    match v {
        Value::Bool(b) => ValueSortKey::Bool(b),
        Value::Int(n) => ValueSortKey::Int(n),
        Value::Enum(e) => ValueSortKey::Enum(e),
        Value::Region(r) => ValueSortKey::Region(r),
        Value::Set(s) => ValueSortKey::Set(s.words()),
        Value::Map(m) => ValueSortKey::Map(m),
        Value::List { len, elems } => ValueSortKey::List(len, elems),
    }
}

fn push_variant_signature(
    prog: &CompiledProgram,
    vars: &[Value],
    eid: u16,
    k: u16,
    sig: &mut Vec<SigAtom>,
) {
    for (var, &val) in prog.vars.iter().zip(vars.iter()) {
        match (&var.ty, val) {
            (IrType::Set(seid), Value::Set(bits)) if *seid == eid => {
                sig.push(SigAtom::SetBit(bits.contains(k as u32)));
            }
            (IrType::Map { key, value }, Value::Map(packed)) if *key == eid => {
                sig.push(SigAtom::MapVal(value_sort_key(
                    prog.map_get(value, packed, k),
                )));
            }
            (IrType::List { elem, .. }, Value::List { len, elems })
                if matches!(elem.as_ref(), IrType::Enum(seid) if *seid == eid) =>
            {
                let mut pos_mask = 0u16;
                for (i, &slot) in elems[..(len as usize).min(16)].iter().enumerate() {
                    if slot == k {
                        pos_mask |= 1u16 << i;
                    }
                }
                sig.push(SigAtom::ListPosMask(pos_mask));
            }
            _ => {}
        }
    }
}

fn permute_vars_for_enum(
    prog: &CompiledProgram,
    vars: &mut [Value],
    perm: &EnumPerm,
) {
    let eid = perm.enum_id;
    let n = perm.new_for_old.len();
    for (var, val) in prog.vars.iter().zip(vars.iter_mut()) {
        match (&var.ty, *val) {
            (IrType::Set(seid), Value::Set(bits)) if *seid == eid => {
                let mut new_bits = jaquay_ir::BitSet256::EMPTY;
                for old_k in 0..n {
                    if bits.contains(old_k as u32) {
                        let new_k = perm.new_for_old[old_k] as u32;
                        new_bits.set(new_k);
                    }
                }
                *val = Value::Set(new_bits);
            }
            (IrType::Map { key, value }, Value::Map(packed)) if *key == eid => {
                let mut new_packed = 0u64;
                for old_k in 0..n {
                    let entry = prog.map_get(value, packed, old_k as u16);
                    let new_k = perm.new_for_old[old_k];
                    if let Some(updated) = prog.map_set(value, new_packed, new_k, entry) {
                        new_packed = updated;
                    }
                }
                *val = Value::Map(new_packed);
            }
            (IrType::List { elem, .. }, Value::List { len, mut elems })
                if matches!(elem.as_ref(), IrType::Enum(seid) if *seid == eid) =>
            {
                for slot in &mut elems[..(len as usize).min(16)] {
                    *slot = perm.new_for_old[*slot as usize];
                }
                *val = Value::List { len, elems };
            }
            _ => {}
        }
    }
}

/// Canonicalizes `state` modulo all `symmetric enum` permutations in `prog`.
/// Returns `(canonical_state, perms)` where applying `perms` to `state` yields `canonical_state`.
pub fn canonicalize_state(
    prog: &CompiledProgram,
    state: &WorldState,
) -> (WorldState, Vec<EnumPerm>) {
    if !has_symmetric_enums(prog) {
        return (state.clone(), Vec::new());
    }

    let mut canon = state.clone();
    let mut perms = Vec::new();

    for en in &prog.enums {
        if !en.symmetric {
            continue;
        }
        let eid = en.id;
        let n = en.variants.len();
        if n <= 1 {
            continue;
        }

        // Build exact lexicographic signature for each variant `k in 0..n` across every
        // `set<E>`, `map<E, V>`, and `list<E, N>` variable in `canon.vars` and `dialogue.entry_vars`.
        let mut sigs: Vec<(Vec<SigAtom>, u16)> = (0..n)
            .map(|k| {
                let k_u16 = k as u16;
                let mut sig = Vec::new();
                push_variant_signature(prog, &canon.vars, eid, k_u16, &mut sig);
                if let Some(ref d) = canon.dialogue {
                    push_variant_signature(prog, &d.entry_vars, eid, k_u16, &mut sig);
                }
                (sig, k_u16)
            })
            .collect();

        sigs.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));

        let mut old_for_new = vec![0u16; n];
        let mut new_for_old = vec![0u16; n];
        for (new_idx, &(_, old_idx)) in sigs.iter().enumerate() {
            old_for_new[new_idx] = old_idx;
            new_for_old[old_idx as usize] = new_idx as u16;
        }
        let perm = EnumPerm {
            enum_id: eid,
            new_for_old,
            old_for_new,
        };
        if !perm.is_identity() {
            permute_vars_for_enum(prog, canon.vars.as_mut_slice(), &perm);
            if let Some(ref mut d) = canon.dialogue {
                permute_vars_for_enum(prog, d.entry_vars.as_mut_slice(), &perm);
            }
            perms.push(perm);
        }
    }

    (canon, perms)
}

/// Applies a set of enum permutations (`old -> new`) to a `TransitionLabel` (action args & picks).
pub fn permute_label(
    prog: &CompiledProgram,
    perms: &[EnumPerm],
    label: &TransitionLabel,
) -> TransitionLabel {
    if perms.is_empty() {
        return label.clone();
    }
    let find_perm = |eid: u16| perms.iter().find(|p| p.enum_id == eid);
    match label {
        TransitionLabel::Action {
            action_id,
            branch,
            args,
            picks,
        } => {
            let act = &prog.actions[*action_id as usize];
            let new_args = args
                .iter()
                .zip(act.params.iter())
                .map(|(&val, param)| match (&param.ty, val) {
                    (IrType::Enum(eid), Value::Enum(vid)) => {
                        if let Some(p) = find_perm(*eid) {
                            Value::Enum(p.new_for_old[vid as usize])
                        } else {
                            val
                        }
                    }
                    _ => val,
                })
                .collect();
            let new_picks = picks
                .iter()
                .map(|&(eid, vid)| {
                    if let Some(p) = find_perm(eid) {
                        (eid, p.new_for_old[vid as usize])
                    } else {
                        (eid, vid)
                    }
                })
                .collect();
            TransitionLabel::Action {
                action_id: *action_id,
                branch: branch.clone(),
                args: new_args,
                picks: new_picks,
            }
        }
        other => other.clone(),
    }
}

/// Lifts a path of `(canonical_edge_label, child_canon_perms)` recorded on a symmetry-reduced
/// `StateGraph` back into a 100% concrete unpermuted trace from `init` that replays verbatim
/// through `jaquay_ir::replay_trace`.
pub fn lift_concrete_trace(
    prog: &CompiledProgram,
    edges: &[(TransitionLabel, Vec<EnumPerm>)],
) -> Vec<TransitionLabel> {
    if !has_symmetric_enums(prog) {
        return edges.iter().map(|(l, _)| l.clone()).collect();
    }
    // Maintain `cum_to_concrete[eid]`: maps canonical variant IDs at the current state to
    // concrete variant IDs along the lifted concrete execution from `init`.
    let mut cum: Vec<EnumPerm> = prog
        .enums
        .iter()
        .filter(|e| e.symmetric)
        .map(|e| EnumPerm::identity(e.id, e.variants.len()))
        .collect();

    let mut out = Vec::with_capacity(edges.len());
    for (lbl, step_perms) in edges {
        // Lift the label from canonical coordinates to concrete coordinates
        out.push(permute_label(prog, &cum, lbl));
        // Next state was canonicalized by `step_perms` (`raw_next -> canon_next`),
        // so `canon_next -> concrete_next` is `step_perms.inverse() ; cum`.
        for sp in step_perms {
            if let Some(entry) = cum.iter_mut().find(|p| p.enum_id == sp.enum_id) {
                *entry = sp.inverse().compose(entry);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use jaquay_ir::BitSet256;
    use proptest::prelude::*;

    fn arb_value() -> impl Strategy<Value = Value> {
        prop_oneof![
            any::<bool>().prop_map(Value::Bool),
            any::<i64>().prop_map(Value::Int),
            any::<u16>().prop_map(Value::Enum),
            any::<u16>().prop_map(Value::Region),
            any::<[u64; 4]>().prop_map(|w| Value::Set(BitSet256(w))),
            any::<u64>().prop_map(Value::Map),
            (0u8..=16u8, any::<[u16; 16]>()).prop_map(|(len, elems)| Value::List { len, elems }),
        ]
    }

    #[test]
    fn value_sort_key_distinguishes_former_xor_rotate_and_poly_hash_collisions() {
        // Former `Value::Set` hash `w0 ^ w1.rotate_left(13)` gave 0 for both sets below:
        let s1 = Value::Set(BitSet256([0, 0, 0, 0]));
        let s2 = Value::Set(BitSet256([1u64 << 13, 1, 0, 0]));
        assert_ne!(s1, s2);
        assert_ne!(value_sort_key(s1), value_sort_key(s2));

        // Former `Value::List` rolling hash `h * 31 + x` collided on [0, 31] vs [1, 0]:
        let mut e1 = [0u16; 16];
        e1[0] = 0;
        e1[1] = 31;
        let mut e2 = [0u16; 16];
        e2[0] = 1;
        e2[1] = 0;
        let l1 = Value::List { len: 2, elems: e1 };
        let l2 = Value::List { len: 2, elems: e2 };
        assert_ne!(l1, l2);
        assert_ne!(value_sort_key(l1), value_sort_key(l2));
    }

    proptest! {
        #[test]
        fn value_sort_key_is_strictly_injective(v1 in arb_value(), v2 in arb_value()) {
            prop_assert_eq!(value_sort_key(v1) == value_sort_key(v2), v1 == v2);
        }
    }
}
