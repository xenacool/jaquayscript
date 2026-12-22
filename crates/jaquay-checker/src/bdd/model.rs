//! Symbolic state model container and bit-level variable slot encoding.

use super::bv::*;
use super::layout::*;
use super::{Bdd, BddManager, FALSE, SymbolicError, TRUE};
use jaquay_ir::{CompiledProgram, IrExpr, IrParam, IrType, Value};
use std::collections::HashSet;

pub(crate) struct TransPartition {
    pub(crate) rel: Bdd,
    pub(crate) mod_bits_set: HashSet<u32>,
    pub(crate) mod_curr_cube: usize,
    pub(crate) mod_next_cube: usize,
    /// State variable IDs whose bits are explicitly constrained in `rel` (others stay `x' == x`).
    pub(crate) mod_vars: HashSet<u16>,
}

pub(crate) struct SymbolicModel<'a> {
    pub(crate) prog: &'a CompiledProgram,
    pub(crate) mgr: BddManager,
    pub(crate) slots: Vec<SlotLayout>,
    pub(crate) dlg: DialogueBddLayout,
    pub(crate) num_state_bits: usize,
    pub(crate) valid_domain: Bdd,
    pub(crate) init: Bdd,
    pub(crate) partitions: Vec<TransPartition>,
    pub(crate) error_bdd: Bdd,
    /// Per-reaction-table, per-arm pre-state BDD guard (`match_arm_guards[table_id][arm_idx]`).
    pub(crate) match_arm_guards: Vec<Vec<Bdd>>,
    /// Per-companion-interjection pre-state BDD guard (`interjection_guards[interjection_id]`).
    pub(crate) interjection_guards: Vec<Bdd>,
    /// Per-passive/anti-passive voice check pre-state BDD guard (`passive_guards[passive_id]`).
    pub(crate) passive_guards: Vec<Bdd>,
    /// Per-passive/anti-passive ambient-node pre-state BDD guard (post-state == pre-state).
    pub(crate) ambient_passive_guards: Vec<Bdd>,
    /// Per-passive/anti-passive non-ambient dialogue transition partition indices in `self.partitions`.
    pub(crate) passive_trans: Vec<Vec<usize>>,
    /// Lazy cached symbolic NavMap adjacency (`adj[u][v]`) and transitive closure (`reach[u][v]`).
    pub(crate) nav_adj: Option<Vec<Vec<Bdd>>>,
    pub(crate) nav_reach: Option<Vec<Vec<Bdd>>>,
    /// Temporary mid-dialogue symbolic context active during straight-line Yarn execution.
    pub(crate) active_dlg: Option<SymDialogueCtx>,
}

#[derive(Clone)]
pub(super) struct SymFrame {
    pub(crate) path_cond: Bdd,
    pub(crate) vars: Vec<SymVal>,
    pub(crate) locals: Vec<Value>,
}

impl<'a> SymbolicModel<'a> {
    pub(crate) fn push_partition(&mut self, rel: Bdd, mod_vars: &[u16]) -> Result<(), SymbolicError> {
        self.push_partition_with_bits(rel, mod_vars, &[])
    }

    pub(crate) fn push_partition_with_bits(
        &mut self,
        rel: Bdd,
        mod_vars: &[u16],
        extra_mod_bits: &[u32],
    ) -> Result<(), SymbolicError> {
        let mut mod_bits = Vec::new();
        let mut mod_var_set = HashSet::new();
        for &vid in mod_vars {
            mod_var_set.insert(vid);
            self.slots[vid as usize].collect_bits(&mut mod_bits);
        }
        mod_bits.extend_from_slice(extra_mod_bits);
        mod_bits.sort_unstable();
        mod_bits.dedup();
        let curr_cube_vars: Vec<u32> = mod_bits.iter().map(|&b| 2 * b).collect();
        let next_cube_vars: Vec<u32> = mod_bits.iter().map(|&b| 2 * b + 1).collect();
        let mod_curr_cube = self.mgr.register_cube(&curr_cube_vars);
        let mod_next_cube = self.mgr.register_cube(&next_cube_vars);
        let mod_bits_set: HashSet<u32> = mod_bits.into_iter().collect();
        self.partitions.push(TransPartition {
            rel,
            mod_bits_set,
            mod_curr_cube,
            mod_next_cube,
            mod_vars: mod_var_set,
        });
        Ok(())
    }

    pub(crate) fn slot_valid_curr(&mut self, slot: &SlotLayout) -> Result<Bdd, SymbolicError> {
        match slot {
            SlotLayout::Bool { .. } | SlotLayout::Set { .. } => Ok(TRUE),
            SlotLayout::IntRange { lo, hi, bits } => {
                if bits.is_empty() {
                    return Ok(TRUE);
                }
                let span = (*hi as i128 - *lo as i128) as u64;
                let curr_bits = self.curr_bit_bdds(bits)?;
                sym_unsigned_le_const(&mut self.mgr, &curr_bits, span)
            }
            SlotLayout::Enum { count, bits, .. } | SlotLayout::Region { count, bits } => {
                if bits.is_empty() || *count <= 1 {
                    return Ok(TRUE);
                }
                let curr_bits = self.curr_bit_bdds(bits)?;
                sym_unsigned_le_const(&mut self.mgr, &curr_bits, (*count - 1) as u64)
            }
            SlotLayout::Map { entries, .. } => {
                let mut acc = TRUE;
                for e in entries {
                    let ev = self.slot_valid_curr(e)?;
                    acc = self.mgr.and(acc, ev)?;
                }
                Ok(acc)
            }
            SlotLayout::List {
                elem_ty,
                max_len,
                len_bits,
                elems,
            } => {
                let lbits = self.curr_bit_bdds(len_bits)?;
                let mut acc = sym_unsigned_le_const(&mut self.mgr, &lbits, *max_len as u64)?;
                let len_int = sym_int_from_unsigned(&lbits);
                let zero = self.prog.list_decode_elem(elem_ty, 0);
                for (i, es) in elems.iter().enumerate() {
                    let active = sym_int_lt(&mut self.mgr, &sym_int_const(i as i64), &len_int)?;
                    let ev = self.slot_valid_curr(es)?;
                    let is_zero = self.encode_slot_const(es, zero, false)?;
                    let slot_ok = self.mgr.ite(active, ev, is_zero)?;
                    acc = self.mgr.and(acc, slot_ok)?;
                }
                Ok(acc)
            }
        }
    }

    pub(crate) fn curr_bit_bdds(&mut self, bits: &[u32]) -> Result<Vec<Bdd>, SymbolicError> {
        bits.iter().map(|&b| self.mgr.var(2 * b)).collect()
    }

    pub(crate) fn next_bit_bdds(&mut self, bits: &[u32]) -> Result<Vec<Bdd>, SymbolicError> {
        bits.iter().map(|&b| self.mgr.var(2 * b + 1)).collect()
    }

    pub(crate) fn curr_state_sym_vars(&mut self) -> Result<Vec<SymVal>, SymbolicError> {
        let slots = self.slots.clone();
        slots.iter().map(|s| self.slot_to_curr_sym(s)).collect()
    }

    pub(crate) fn next_state_sym_vars(&mut self) -> Result<Vec<SymVal>, SymbolicError> {
        let slots = self.slots.clone();
        slots.iter().map(|s| self.slot_to_next_sym(s)).collect()
    }

    pub(crate) fn slot_to_curr_sym(&mut self, slot: &SlotLayout) -> Result<SymVal, SymbolicError> {
        self.slot_to_sym(slot, false)
    }

    pub(crate) fn slot_to_next_sym(&mut self, slot: &SlotLayout) -> Result<SymVal, SymbolicError> {
        self.slot_to_sym(slot, true)
    }

    pub(crate) fn slot_to_sym(&mut self, slot: &SlotLayout, next: bool) -> Result<SymVal, SymbolicError> {
        let get_bits = |m: &mut Self, bits: &[u32]| -> Result<Vec<Bdd>, SymbolicError> {
            if next {
                m.next_bit_bdds(bits)
            } else {
                m.curr_bit_bdds(bits)
            }
        };
        match slot {
            SlotLayout::Bool { bit } => {
                let v = if next { 2 * bit + 1 } else { 2 * bit };
                Ok(SymVal::Bool(self.mgr.var(v)?))
            }
            SlotLayout::IntRange { lo, bits, .. } => {
                let u_bits = get_bits(self, bits)?;
                let u = sym_int_from_unsigned(&u_bits);
                let val = if *lo == 0 {
                    u
                } else {
                    sym_int_add(&mut self.mgr, &u, &sym_int_const(*lo))?
                };
                Ok(SymVal::Int(val))
            }
            SlotLayout::Enum { enum_id, bits, .. } => Ok(SymVal::Enum {
                enum_id: *enum_id,
                bits: get_bits(self, bits)?,
            }),
            SlotLayout::Region { bits, .. } => Ok(SymVal::Region {
                bits: get_bits(self, bits)?,
            }),
            SlotLayout::Set { enum_id, bits } => Ok(SymVal::Set {
                enum_id: *enum_id,
                bits: get_bits(self, bits)?,
            }),
            SlotLayout::Map {
                key_enum,
                value_ty,
                entries,
            } => {
                let mut sym_entries = Vec::with_capacity(entries.len());
                for e in entries {
                    sym_entries.push(self.slot_to_sym(e, next)?);
                }
                Ok(SymVal::Map {
                    key_enum: *key_enum,
                    value_ty: value_ty.clone(),
                    entries: sym_entries,
                })
            }
            SlotLayout::List {
                elem_ty,
                max_len,
                len_bits,
                elems,
            } => {
                let lbits = get_bits(self, len_bits)?;
                let len = sym_int_from_unsigned(&lbits);
                let mut sym_elems = Vec::with_capacity(elems.len());
                for e in elems {
                    sym_elems.push(self.slot_to_sym(e, next)?);
                }
                Ok(SymVal::List {
                    elem_ty: elem_ty.clone(),
                    max_len: *max_len,
                    len,
                    elems: sym_elems,
                })
            }
        }
    }

    pub(crate) fn encode_region_eq(&mut self, loc_vid: u16, region: u16) -> Result<Bdd, SymbolicError> {
        let SlotLayout::Region { bits, .. } = &self.slots[loc_vid as usize].clone() else {
            return Err(SymbolicError::Unsupported("loc variable is not region".into()));
        };
        let curr_bits = self.curr_bit_bdds(bits)?;
        let target = sym_unsigned_const(region as u64, bits.len());
        sym_unsigned_eq(&mut self.mgr, &curr_bits, &target)
    }

    pub(crate) fn encode_slot_next_const(&mut self, slot: &SlotLayout, val: Value) -> Result<Bdd, SymbolicError> {
        self.encode_slot_const(slot, val, true)
    }

    pub(crate) fn encode_slot_const(
        &mut self,
        slot: &SlotLayout,
        val: Value,
        next: bool,
    ) -> Result<Bdd, SymbolicError> {
        let var_of = |b: u32| if next { 2 * b + 1 } else { 2 * b };
        match (slot, val) {
            (SlotLayout::Bool { bit }, Value::Bool(b)) => {
                if b {
                    self.mgr.var(var_of(*bit))
                } else {
                    self.mgr.nvar(var_of(*bit))
                }
            }
            (SlotLayout::IntRange { lo, bits, .. }, Value::Int(v)) => {
                let u = (v - *lo) as u64;
                let mut acc = TRUE;
                for (i, &b) in bits.iter().enumerate() {
                    let lit = if ((u >> i) & 1) != 0 {
                        self.mgr.var(var_of(b))?
                    } else {
                        self.mgr.nvar(var_of(b))?
                    };
                    acc = self.mgr.and(acc, lit)?;
                }
                Ok(acc)
            }
            (SlotLayout::Enum { bits, .. }, Value::Enum(e)) => {
                let mut acc = TRUE;
                for (i, &b) in bits.iter().enumerate() {
                    let lit = if ((e as u64 >> i) & 1) != 0 {
                        self.mgr.var(var_of(b))?
                    } else {
                        self.mgr.nvar(var_of(b))?
                    };
                    acc = self.mgr.and(acc, lit)?;
                }
                Ok(acc)
            }
            (SlotLayout::Region { bits, .. }, Value::Region(r)) => {
                let mut acc = TRUE;
                for (i, &b) in bits.iter().enumerate() {
                    let lit = if ((r as u64 >> i) & 1) != 0 {
                        self.mgr.var(var_of(b))?
                    } else {
                        self.mgr.nvar(var_of(b))?
                    };
                    acc = self.mgr.and(acc, lit)?;
                }
                Ok(acc)
            }
            (SlotLayout::Set { bits, .. }, Value::Set(mask)) => {
                let mut acc = TRUE;
                for (i, &b) in bits.iter().enumerate() {
                    let lit = if mask.contains(i as u32) {
                        self.mgr.var(var_of(b))?
                    } else {
                        self.mgr.nvar(var_of(b))?
                    };
                    acc = self.mgr.and(acc, lit)?;
                }
                Ok(acc)
            }
            (
                SlotLayout::Map {
                    value_ty, entries, ..
                },
                Value::Map(packed),
            ) => {
                let mut acc = TRUE;
                for (k, entry_slot) in entries.iter().enumerate() {
                    let ev = self.prog.map_get(value_ty, packed, k as u16);
                    let ec = self.encode_slot_const(entry_slot, ev, next)?;
                    acc = self.mgr.and(acc, ec)?;
                }
                Ok(acc)
            }
            (
                SlotLayout::List {
                    elem_ty,
                    len_bits,
                    elems: elem_slots,
                    ..
                },
                Value::List { len, elems },
            ) => {
                let mut acc = TRUE;
                for (i, &b) in len_bits.iter().enumerate() {
                    let lit = if ((len as u64 >> i) & 1) != 0 {
                        self.mgr.var(var_of(b))?
                    } else {
                        self.mgr.nvar(var_of(b))?
                    };
                    acc = self.mgr.and(acc, lit)?;
                }
                for (i, es) in elem_slots.iter().enumerate() {
                    let raw = if i < len as usize { elems[i] } else { 0 };
                    let ev = self.prog.list_decode_elem(elem_ty, raw);
                    let ec = self.encode_slot_const(es, ev, next)?;
                    acc = self.mgr.and(acc, ec)?;
                }
                Ok(acc)
            }
            _ => Err(SymbolicError::Unsupported("value/slot mismatch during encoding".into())),
        }
    }

    pub(crate) fn encode_slot_next_eq(&mut self, slot: &SlotLayout, val: &SymVal) -> Result<Bdd, SymbolicError> {
        match (slot, val) {
            (SlotLayout::Bool { bit }, SymVal::Bool(b)) => {
                let nv = self.mgr.var(2 * bit + 1)?;
                self.mgr.iff(nv, *b)
            }
            (SlotLayout::IntRange { lo, bits, .. }, SymVal::Int(iv)) => {
                let u = if *lo == 0 {
                    iv.clone()
                } else {
                    sym_int_sub(&mut self.mgr, iv, &sym_int_const(*lo))?
                };
                let mut acc = TRUE;
                let sign = *u.bits.last().unwrap_or(&FALSE);
                for (i, &b) in bits.iter().enumerate() {
                    let nv = self.mgr.var(2 * b + 1)?;
                    let vb = u.bits.get(i).copied().unwrap_or(sign);
                    let eq = self.mgr.iff(nv, vb)?;
                    acc = self.mgr.and(acc, eq)?;
                }
                Ok(acc)
            }
            (SlotLayout::Enum { bits, .. }, SymVal::Enum { bits: vbits, .. })
            | (SlotLayout::Region { bits, .. }, SymVal::Region { bits: vbits })
            | (SlotLayout::Set { bits, .. }, SymVal::Set { bits: vbits, .. }) => {
                let mut acc = TRUE;
                for (i, &b) in bits.iter().enumerate() {
                    let nv = self.mgr.var(2 * b + 1)?;
                    let vb = vbits.get(i).copied().unwrap_or(FALSE);
                    let eq = self.mgr.iff(nv, vb)?;
                    acc = self.mgr.and(acc, eq)?;
                }
                Ok(acc)
            }
            (SlotLayout::Map { entries, .. }, SymVal::Map { entries: ventries, .. }) => {
                let mut acc = TRUE;
                for (es, ev) in entries.iter().zip(ventries.iter()) {
                    let eq = self.encode_slot_next_eq(es, ev)?;
                    acc = self.mgr.and(acc, eq)?;
                }
                Ok(acc)
            }
            (
                SlotLayout::List {
                    elem_ty,
                    len_bits,
                    elems: eslots,
                    ..
                },
                SymVal::List {
                    len: vlen,
                    elems: velems,
                    ..
                },
            ) => {
                let mut acc = TRUE;
                let sign = *vlen.bits.last().unwrap_or(&FALSE);
                for (i, &b) in len_bits.iter().enumerate() {
                    let nv = self.mgr.var(2 * b + 1)?;
                    let vb = vlen.bits.get(i).copied().unwrap_or(sign);
                    let eq = self.mgr.iff(nv, vb)?;
                    acc = self.mgr.and(acc, eq)?;
                }
                let zero = sym_zero_scalar(elem_ty);
                for (i, es) in eslots.iter().enumerate() {
                    let active = sym_int_lt(&mut self.mgr, &sym_int_const(i as i64), vlen)?;
                    let raw_ev = velems.get(i).unwrap_or(&zero);
                    let canon_ev = sym_val_ite(&mut self.mgr, active, raw_ev, &zero)?;
                    let eq = self.encode_slot_next_eq(es, &canon_ev)?;
                    acc = self.mgr.and(acc, eq)?;
                }
                Ok(acc)
            }
            _ => Err(SymbolicError::Unsupported("slot/symval mismatch in next-state encoding".into())),
        }
    }
}

pub(crate) fn enumerate_action_arg_tuples(
    prog: &CompiledProgram,
    aid: u16,
) -> Result<Vec<Vec<Value>>, SymbolicError> {
    let params = &prog.actions[aid as usize].params;
    let mut out = vec![Vec::new()];
    for p in params {
        let vals = param_domain(prog, p)?;
        let mut next = Vec::with_capacity(out.len() * vals.len());
        for prefix in &out {
            for &v in &vals {
                let mut row = prefix.clone();
                row.push(v);
                next.push(row);
            }
        }
        out = next;
    }
    Ok(out)
}

pub(crate) fn param_domain(prog: &CompiledProgram, p: &IrParam) -> Result<Vec<Value>, SymbolicError> {
    match &p.ty {
        IrType::Bool => Ok(vec![Value::Bool(false), Value::Bool(true)]),
        IrType::Enum(eid) => Ok((0..prog.enums[*eid as usize].variants.len())
            .map(|i| Value::Enum(i as u16))
            .collect()),
        IrType::Region => Ok((0..prog.regions.len())
            .map(|i| Value::Region(i as u16))
            .collect()),
        IrType::IntRange { lo, hi } => Ok((*lo..=*hi).map(Value::Int).collect()),
        other => Err(SymbolicError::Unsupported(format!(
            "action parameter '{}' of type {other:?}",
            p.name
        ))),
    }
}

pub(crate) fn collect_primed_vars(expr: &IrExpr, out: &mut HashSet<u16>) {
    expr.visit_preorder(|node| {
        if let IrExpr::PrimedVar(id) = node {
            out.insert(*id);
        }
    });
}
