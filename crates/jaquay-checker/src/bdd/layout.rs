//! Bit-slot layout allocation for state variables and Yarn dialogue pause/lock state.

use super::bv::*;
use super::{Bdd, SymbolicError};
use jaquay_ir::{
    CompiledProgram, DialogueInstr, IrExpr, IrInlineCheckKind, IrReopenTrigger, IrType, Value,
};
use jaquay_kernel::v1;
use jaquay_lang::{BinaryOp, QuantKind, UnaryOp};
use std::collections::{BTreeSet, HashMap, HashSet, VecDeque};

#[derive(Debug, Clone)]
pub(crate) enum SlotLayout {
    Bool { bit: u32 },
    IntRange { lo: i64, hi: i64, bits: Vec<u32> },
    Enum { enum_id: u16, count: usize, bits: Vec<u32> },
    Region { count: usize, bits: Vec<u32> },
    Set { enum_id: u16, bits: Vec<u32> },
    Map {
        key_enum: u16,
        value_ty: IrType,
        entries: Vec<SlotLayout>,
    },
    List {
        elem_ty: IrType,
        max_len: u8,
        len_bits: Vec<u32>,
        elems: Vec<SlotLayout>,
    },
}

impl SlotLayout {
    pub(crate) fn collect_bits(&self, out: &mut Vec<u32>) {
        match self {
            SlotLayout::Bool { bit } => out.push(*bit),
            SlotLayout::IntRange { bits, .. }
            | SlotLayout::Enum { bits, .. }
            | SlotLayout::Region { bits, .. }
            | SlotLayout::Set { bits, .. } => out.extend_from_slice(bits),
            SlotLayout::Map { entries, .. } => {
                for e in entries {
                    e.collect_bits(out);
                }
            }
            SlotLayout::List {
                len_bits, elems, ..
            } => {
                out.extend_from_slice(len_bits);
                for e in elems {
                    e.collect_bits(out);
                }
            }
        }
    }
}

pub(in crate::bdd) fn alloc_slot(
    prog: &CompiledProgram,
    ty: &IrType,
    max_int_bits: u32,
    next_bit: &mut u32,
) -> Result<SlotLayout, SymbolicError> {
    match ty {
        IrType::Bool => {
            let bit = *next_bit;
            *next_bit += 1;
            Ok(SlotLayout::Bool { bit })
        }
        IrType::IntRange { lo, hi } => {
            let count = (*hi as i128 - *lo as i128 + 1) as u128;
            let width = bits_needed_unsigned(count);
            if width > max_int_bits {
                return Err(SymbolicError::Unsupported(format!(
                    "int[{lo}..{hi}] requires {width} bits, exceeding max_int_bits={max_int_bits}"
                )));
            }
            let mut bits = Vec::with_capacity(width as usize);
            for _ in 0..width {
                bits.push(*next_bit);
                *next_bit += 1;
            }
            Ok(SlotLayout::IntRange {
                lo: *lo,
                hi: *hi,
                bits,
            })
        }
        IrType::Enum(eid) => {
            let count = prog.enums[*eid as usize].variants.len();
            let width = bits_needed_unsigned(count as u128);
            let mut bits = Vec::with_capacity(width as usize);
            for _ in 0..width {
                bits.push(*next_bit);
                *next_bit += 1;
            }
            Ok(SlotLayout::Enum {
                enum_id: *eid,
                count,
                bits,
            })
        }
        IrType::Region => {
            let count = prog.regions.len();
            let width = bits_needed_unsigned(count as u128);
            let mut bits = Vec::with_capacity(width as usize);
            for _ in 0..width {
                bits.push(*next_bit);
                *next_bit += 1;
            }
            Ok(SlotLayout::Region { count, bits })
        }
        IrType::RegionSet => {
            let count = prog.regions.len();
            let mut bits = Vec::with_capacity(count);
            for _ in 0..count {
                bits.push(*next_bit);
                *next_bit += 1;
            }
            Ok(SlotLayout::Set {
                enum_id: u16::MAX,
                bits,
            })
        }
        IrType::Set(eid) => {
            let count = prog.enums[*eid as usize].variants.len();
            let mut bits = Vec::with_capacity(count);
            for _ in 0..count {
                bits.push(*next_bit);
                *next_bit += 1;
            }
            Ok(SlotLayout::Set {
                enum_id: *eid,
                bits,
            })
        }
        IrType::Map { key, value } => {
            let count = prog.enums[*key as usize].variants.len();
            let mut entries = Vec::with_capacity(count);
            for _ in 0..count {
                entries.push(alloc_slot(prog, value, max_int_bits, next_bit)?);
            }
            Ok(SlotLayout::Map {
                key_enum: *key,
                value_ty: (**value).clone(),
                entries,
            })
        }
        IrType::List { elem, max_len } => {
            let len_width = bits_needed_unsigned((*max_len as u128) + 1);
            let mut len_bits = Vec::with_capacity(len_width as usize);
            for _ in 0..len_width {
                len_bits.push(*next_bit);
                *next_bit += 1;
            }
            let mut elems = Vec::with_capacity(*max_len as usize);
            for _ in 0..(*max_len as usize) {
                elems.push(alloc_slot(prog, elem, max_int_bits, next_bit)?);
            }
            Ok(SlotLayout::List {
                elem_ty: (**elem).clone(),
                max_len: *max_len,
                len_bits,
                elems,
            })
        }
    }
}

pub(crate) fn decode_slot(prog: &CompiledProgram, slot: &SlotLayout, bit_vals: &[bool]) -> Value {
    let read_u64 = |bits: &[u32]| -> u64 {
        let mut acc = 0u64;
        for (i, &b) in bits.iter().enumerate() {
            if bit_vals[b as usize] {
                acc |= 1u64 << i;
            }
        }
        acc
    };
    match slot {
        SlotLayout::Bool { bit } => Value::Bool(bit_vals[*bit as usize]),
        SlotLayout::IntRange { lo, bits, .. } => Value::Int(*lo + read_u64(bits) as i64),
        SlotLayout::Enum { bits, .. } => Value::Enum(read_u64(bits) as u16),
        SlotLayout::Region { bits, .. } => Value::Region(read_u64(bits) as u16),
        SlotLayout::Set { bits, .. } => {
            let mut mask = jaquay_ir::BitSet256::EMPTY;
            for (i, &b) in bits.iter().enumerate() {
                if bit_vals[b as usize] {
                    mask.set(i as u32);
                }
            }
            Value::Set(mask)
        }
        SlotLayout::Map {
            value_ty, entries, ..
        } => {
            let mut packed = 0u64;
            for (k, es) in entries.iter().enumerate() {
                let ev = decode_slot(prog, es, bit_vals);
                if let Some(p) = prog.map_set(value_ty, packed, k as u16, ev) {
                    packed = p;
                }
            }
            Value::Map(packed)
        }
        SlotLayout::List {
            elem_ty,
            len_bits,
            elems: eslots,
            ..
        } => {
            let len = read_u64(len_bits) as u8;
            let mut arr = [0u16; jaquay_ir::MAX_LIST_LEN];
            for (i, es) in eslots.iter().enumerate() {
                if i < len as usize {
                    let ev = decode_slot(prog, es, bit_vals);
                    if let Some(raw) = prog.list_encode_elem(elem_ty, ev) {
                        arr[i] = raw;
                    }
                }
            }
            Value::List { len, elems: arr }
        }
    }
}


/// BDD bit allocation for one inline Yarn check (`<<check>>`, `<<red_check>>`, `<<white_check>>`).
#[derive(Debug, Clone)]
pub(in crate::bdd) enum CheckLockBddSlot {
    /// Passive check: never locks (0 BDD bits).
    Passive,
    /// Red check: 2-bit status (`0 = Open`, `1 = Passed`, `2 = LockedPermanent`).
    Red { status_slot: SlotLayout },
    /// White check: 2-bit status (`0 = Open`, `1 = Passed`, `2 = LockedAtWatermark/LockedWithTriggers`)
    /// plus a bounded watermark register pinned to `wm_lo` whenever `status != 2`, plus optional
    /// per-trigger snapshot bits/registers pinned when `status != 2`.
    White {
        status_slot: SlotLayout,
        wm_slot: SlotLayout,
        wm_lo: i64,
        wm_hi: i64,
        bool_trigger_bits: Vec<u32>,
        int_trigger_slots: Vec<(SlotLayout, i64, i64)>,
    },
}

#[derive(Clone)]
pub(in crate::bdd) struct CheckLockSyms {
    pub(in crate::bdd) statuses: Vec<Option<SymInt>>,
    pub(in crate::bdd) wms: Vec<Option<SymInt>>,
    pub(in crate::bdd) bool_triggers: Vec<Vec<Bdd>>,
    pub(in crate::bdd) int_triggers: Vec<Vec<SymInt>>,
}

/// Unwinds a packed `detour_stack` from bottom (`0`) to top (`depth - 1`), returning caller `node_id`s.
pub(in crate::bdd) fn detour_stack_caller_nodes(mut ds: u64) -> Vec<u16> {
    let depth = v1::detour_depth(ds) as usize;
    let mut rev = Vec::with_capacity(depth);
    for _ in 0..depth {
        let ret_addr = v1::detour_top_packed(ds);
        ds = v1::detour_pop_packed(ds);
        let (ret_node, _) = jaquay_kernel::decode_ret_addr(ret_addr);
        rev.push(ret_node);
    }
    rev.reverse();
    rev
}

/// Sound static interval inference `[lo, hi]` for bounded integer expressions (used to size White
/// Check watermark registers and `decreases:` measure registers without over-allocating bits).
fn infer_int_expr_bounds(prog: &CompiledProgram, expr: &IrExpr) -> Option<(i64, i64)> {
    match expr {
        IrExpr::Const(Value::Int(k)) => Some((*k, *k)),
        IrExpr::Var(vid) | IrExpr::OldVar(vid) | IrExpr::PrimedVar(vid) => {
            match prog.vars.get(*vid as usize)?.ty {
                IrType::IntRange { lo, hi } => Some((lo, hi)),
                _ => None,
            }
        }
        IrExpr::VisitCount(_) => Some((0, 255)),
        IrExpr::Unary(UnaryOp::Neg, inner) => {
            let (lo, hi) = infer_int_expr_bounds(prog, inner)?;
            Some((hi.checked_neg()?, lo.checked_neg()?))
        }
        IrExpr::Unary(UnaryOp::Abs, inner) => {
            let (lo, hi) = infer_int_expr_bounds(prog, inner)?;
            let a = lo.checked_abs()?;
            let b = hi.checked_abs()?;
            let min_v = if lo <= 0 && hi >= 0 { 0 } else { a.min(b) };
            Some((min_v, a.max(b)))
        }
        IrExpr::Binary(op, lhs, rhs) => {
            let (l1, h1) = infer_int_expr_bounds(prog, lhs)?;
            let (l2, h2) = infer_int_expr_bounds(prog, rhs)?;
            match op {
                BinaryOp::Add | BinaryOp::SatAdd => Some((l1.checked_add(l2)?, h1.checked_add(h2)?)),
                BinaryOp::Sub | BinaryOp::SatSub => Some((l1.checked_sub(h2)?, h1.checked_sub(l2)?)),
                BinaryOp::Mul => {
                    let cs = [
                        l1.checked_mul(l2)?,
                        l1.checked_mul(h2)?,
                        h1.checked_mul(l2)?,
                        h1.checked_mul(h2)?,
                    ];
                    Some((*cs.iter().min()?, *cs.iter().max()?))
                }
                BinaryOp::Div => {
                    let m = l1.checked_abs()?.max(h1.checked_abs()?);
                    Some((-m, m))
                }
                BinaryOp::Rem => {
                    let m = l2.checked_abs()?.max(h2.checked_abs()?);
                    Some((-m, m))
                }
                _ => None,
            }
        }
        IrExpr::If {
            then_br, else_br, ..
        } => {
            let (l1, h1) = infer_int_expr_bounds(prog, then_br)?;
            let (l2, h2) = infer_int_expr_bounds(prog, else_br)?;
            Some((l1.min(l2), h1.max(h2)))
        }
        IrExpr::Match { arms, default, .. } => {
            let mut lo = i64::MAX;
            let mut hi = i64::MIN;
            for (_, body) in arms {
                let (bl, bh) = infer_int_expr_bounds(prog, body)?;
                lo = lo.min(bl);
                hi = hi.max(bh);
            }
            if let Some(d) = default {
                let (dl, dh) = infer_int_expr_bounds(prog, d)?;
                lo = lo.min(dl);
                hi = hi.max(dh);
            }
            (lo <= hi).then_some((lo, hi))
        }
        IrExpr::Index {
            value_ty: IrType::IntRange { lo, hi },
            ..
        } => Some((*lo, *hi)),
        IrExpr::ListNth {
            elem_ty: IrType::IntRange { lo, hi },
            ..
        }
        | IrExpr::ListHead {
            elem_ty: IrType::IntRange { lo, hi },
            ..
        }
        | IrExpr::ListLast {
            elem_ty: IrType::IntRange { lo, hi },
            ..
        } => Some((*lo, *hi)),
        IrExpr::Min(a, b) => {
            let (l1, h1) = infer_int_expr_bounds(prog, a)?;
            let (l2, h2) = infer_int_expr_bounds(prog, b)?;
            Some((l1.min(l2), h1.min(h2)))
        }
        IrExpr::Max(a, b) => {
            let (l1, h1) = infer_int_expr_bounds(prog, a)?;
            let (l2, h2) = infer_int_expr_bounds(prog, b)?;
            Some((l1.max(l2), h1.max(h2)))
        }
        IrExpr::Clamp(_, lo_e, hi_e) => {
            let (l1, _) = infer_int_expr_bounds(prog, lo_e)?;
            let (_, h2) = infer_int_expr_bounds(prog, hi_e)?;
            Some((l1, h2))
        }
        IrExpr::Card(set_expr) => {
            if let IrExpr::Var(vid) = set_expr.as_ref() {
                match prog.vars.get(*vid as usize)?.ty {
                    IrType::Set(eid) => Some((0, prog.enums[eid as usize].variants.len() as i64)),
                    IrType::RegionSet => Some((0, prog.regions.len() as i64)),
                    _ => None,
                }
            } else {
                Some((0, 64))
            }
        }
        IrExpr::ListLen(list_expr) => {
            if let IrExpr::Var(vid) = list_expr.as_ref()
                && let IrType::List { max_len, .. } = prog.vars.get(*vid as usize)?.ty
            {
                return Some((0, max_len as i64));
            }
            Some((0, 16))
        }
        IrExpr::Quantifier {
            kind: QuantKind::Count,
            enum_id,
            ..
        } => {
            let max_n = if *enum_id == u16::MAX {
                prog.regions.len() as i64
            } else {
                prog.enums[*enum_id as usize].variants.len() as i64
            };
            Some((0, max_n))
        }
        _ => None,
    }
}

/// A statically reachable dialogue pause state (`Choice` instruction) with its detour call stack.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(in crate::bdd) struct DialoguePausePoint {
    pub(in crate::bdd) node_id: u16,
    pub(in crate::bdd) pc: u16,
    pub(in crate::bdd) detour_stack: u64,
    pub(in crate::bdd) entry_node: u16,
}

/// BDD bit allocations for Yarn dialogue state (zero bits allocated for dialogue-free models).
#[derive(Debug, Clone, Default)]
pub(crate) struct DialogueBddLayout {
    pub(in crate::bdd) pause_points: Vec<DialoguePausePoint>,
    pub(in crate::bdd) pause_index: HashMap<DialoguePausePoint, usize>,
    /// Encodes `0` (not in dialogue) or `1..=pause_points.len()`. `None` if no `Choice` pauses exist.
    pub(in crate::bdd) dialogue_bits: Vec<u32>,
    /// Nodes with `tracks_visited == true`, mapped to 1 BDD bit each.
    pub(in crate::bdd) tracked_nodes: Vec<u16>,
    pub(in crate::bdd) tracked_node_index: HashMap<u16, usize>,
    pub(in crate::bdd) visited_bits: Vec<u32>,
    /// 1 BDD bit per `<<once>>` choice (`0..prog.once_choice_count`).
    pub(in crate::bdd) once_bits: Vec<u32>,
    /// Nodes with `counts_visits == true`, mapped to 8-bit `0..=255` slots.
    pub(in crate::bdd) counted_nodes: Vec<u16>,
    pub(in crate::bdd) counted_node_index: HashMap<u16, usize>,
    pub(in crate::bdd) visit_count_slots: Vec<SlotLayout>,
    /// Variables observed via `old(var)` inside dialogue bodies or `node.ensures`, stored in shadow
    /// slots across `Choice` pause points (pinned to `var.init` whenever not in dialogue).
    pub(in crate::bdd) entry_vars: Vec<u16>,
    pub(in crate::bdd) entry_var_slots: Vec<SlotLayout>,
    /// Per-inline-check BDD lock layout (indexed by `check_id`).
    pub(in crate::bdd) check_lock_slots: Vec<CheckLockBddSlot>,
    /// Bounded `decreases:` measure register stored across `Choice` pauses (`None` if no paused
    /// node has `decreases:`). Stores `(slot, lo, hi)`.
    pub(in crate::bdd) measure_slot: Option<(SlotLayout, i64, i64)>,
    /// Saved caller `decreases:` measure registers for detour call stacks across `Choice` pauses.
    pub(in crate::bdd) saved_measure_slots: Vec<(SlotLayout, i64, i64)>,
    /// Static `[lo, hi]` bounds for `decreases:` evaluation even in pause-free single-turn loops.
    pub(in crate::bdd) measure_bounds: Option<(i64, i64)>,
}

impl DialogueBddLayout {
    pub(in crate::bdd) fn has_pause_points(&self) -> bool {
        !self.pause_points.is_empty()
    }
}

/// Mid-dialogue symbolic context overriding `Visited`, `VisitCount`, `AtNode`, `InDialogue`, and
/// `Enabled` during straight-line instruction execution within a single dialogue turn.
#[derive(Clone)]
pub(crate) struct SymDialogueCtx {
    pub(in crate::bdd) visited_bits: Vec<Bdd>,
    pub(in crate::bdd) visit_counts: Vec<SymInt>,
    pub(in crate::bdd) active_node: u16,
}


/// Discovers all statically reachable Yarn `Choice` pause points and allocates minimal BDD bits
/// for dialogue cursors, `visited` flags, `<<once>>` flags, `visit_count`s, `old()` shadows,
/// inline White/Red check lock slots, and `decreases:` measure slots.
pub(in crate::bdd) fn discover_dialogue_layout(
    prog: &CompiledProgram,
    max_int_bits: u32,
    next_bit: &mut u32,
) -> Result<DialogueBddLayout, SymbolicError> {
    if prog.nodes.is_empty() {
        return Ok(DialogueBddLayout::default());
    }

    // Validate & infer static integer bounds for any `decreases:` measure expressions.
    let mut measure_bounds: Option<(i64, i64)> = None;
    for node in &prog.nodes {
        if node.ambient {
            continue;
        }
        if let Some(dexpr) = &node.decreases {
            let (lo, hi) = infer_int_expr_bounds(prog, dexpr).ok_or_else(|| {
                SymbolicError::Unsupported(format!(
                    "dialogue node '{}' `decreases:` measure cannot be statically bounded for ROBBD encoding",
                    node.title
                ))
            })?;
            measure_bounds = Some(match measure_bounds {
                Some((pl, ph)) => (pl.min(lo), ph.max(hi)),
                None => (lo, hi),
            });
        }
    }
    if let Some((mlo, mhi)) = measure_bounds {
        let span = ((mhi as i128) - (mlo as i128) + 1).max(1) as u128;
        let bits = bits_needed_unsigned(span);
        if bits > max_int_bits {
            return Err(SymbolicError::Unsupported(format!(
                "`decreases:` measure range [{mlo}..{mhi}] requires {bits} bits, exceeding max_int_bits={max_int_bits}"
            )));
        }
    }

    // 1. Static CFG reachability from every location-bound entry node to discover all pause points.
    let mut visited_cfg: HashSet<(u16, u16, u64, u16)> = HashSet::new();
    let mut queue: VecDeque<(u16, u16, u64, u16)> = VecDeque::new();
    let mut pause_points: Vec<DialoguePausePoint> = Vec::new();
    let mut pause_index: HashMap<DialoguePausePoint, usize> = HashMap::new();

    for node in &prog.nodes {
        if node.ambient {
            continue;
        }
        if node.location.is_some() {
            let start = (node.id, 0u16, 0u64, node.id);
            if visited_cfg.insert(start) {
                queue.push_back(start);
            }
        }
    }

    while let Some((node_id, pc, detour_stack, entry_node)) = queue.pop_front() {
        let node = &prog.nodes[node_id as usize];
        let mut push_cfg = |nid: u16, npc: u16, ds: u64, en: u16| {
            let key = (nid, npc, ds, en);
            if visited_cfg.insert(key) {
                queue.push_back(key);
            }
        };
        let Some(instr) = node.instrs.get(pc as usize) else {
            // Fell off end -> Return
            if v1::detour_depth(detour_stack) > 0 {
                let ret_addr = v1::detour_top_packed(detour_stack);
                let popped = v1::detour_pop_packed(detour_stack);
                let (ret_node, ret_pc) = jaquay_kernel::decode_ret_addr(ret_addr);
                push_cfg(ret_node, ret_pc, popped, entry_node);
            }
            continue;
        };

        match instr {
            DialogueInstr::Choice { options } => {
                let pp = DialoguePausePoint {
                    node_id,
                    pc,
                    detour_stack,
                    entry_node,
                };
                pause_index.entry(pp).or_insert_with(|| {
                    let id = pause_points.len() + 1; // 1-based; 0 = not in dialogue
                    pause_points.push(pp);
                    id
                });
                for opt in options {
                    push_cfg(node_id, opt.target_pc, detour_stack, entry_node);
                }
            }
            DialogueInstr::JumpIfFalse { target_pc, .. } => {
                push_cfg(node_id, pc + 1, detour_stack, entry_node);
                push_cfg(node_id, *target_pc, detour_stack, entry_node);
            }
            DialogueInstr::Goto(target) => {
                push_cfg(node_id, *target, detour_stack, entry_node);
            }
            DialogueInstr::NondetBranch { targets } => {
                for (_, target_pc) in targets {
                    push_cfg(node_id, *target_pc, detour_stack, entry_node);
                }
            }
            DialogueInstr::InlineCheck {
                pass_pc, fail_pc, ..
            } => {
                push_cfg(node_id, *pass_pc, detour_stack, entry_node);
                push_cfg(node_id, *fail_pc, detour_stack, entry_node);
            }
            DialogueInstr::JumpNode(target_node) => {
                push_cfg(*target_node, 0, detour_stack, entry_node);
            }
            DialogueInstr::DetourNode {
                target_node,
                return_pc,
            } => {
                if v1::detour_can_push(detour_stack) {
                    let ret_addr = jaquay_kernel::encode_ret_addr(node_id, *return_pc)
                        .expect("compiled node_id/pc fit in 15-bit return address");
                    let pushed = v1::detour_push_packed(detour_stack, ret_addr);
                    push_cfg(*target_node, 0, pushed, entry_node);
                }
            }
            DialogueInstr::Return => {
                if v1::detour_depth(detour_stack) > 0 {
                    let ret_addr = v1::detour_top_packed(detour_stack);
                    let popped = v1::detour_pop_packed(detour_stack);
                    let (ret_node, ret_pc) = jaquay_kernel::decode_ret_addr(ret_addr);
                    push_cfg(ret_node, ret_pc, popped, entry_node);
                }
            }
            DialogueInstr::Stop => {}
            DialogueInstr::Line { .. }
            | DialogueInstr::Set { .. }
            | DialogueInstr::SetIndex { .. }
            | DialogueInstr::DoAction(_)
            | DialogueInstr::DoActionWith { .. }
            | DialogueInstr::Emit { .. }
            | DialogueInstr::Assert(_)
            | DialogueInstr::Assume(_)
            | DialogueInstr::RecordMatchArm { .. }
            | DialogueInstr::RecordInterjection { .. }
            | DialogueInstr::RecordPassiveCheck { .. } => {
                push_cfg(node_id, pc + 1, detour_stack, entry_node);
            }
            DialogueInstr::GuardOnce { skip_pc, .. } => {
                push_cfg(node_id, pc + 1, detour_stack, entry_node);
                push_cfg(node_id, *skip_pc, detour_stack, entry_node);
            }
            DialogueInstr::UncoveredMatch { .. } => {}
        }
    }

    // 2. Allocate BDD bits for dialogue pause point (if any Choice pauses exist).
    let mut dialogue_bits = Vec::new();
    if !pause_points.is_empty() {
        let width = bits_needed_unsigned((pause_points.len() as u128) + 1);
        for _ in 0..width {
            dialogue_bits.push(*next_bit);
            *next_bit += 1;
        }
    }

    // 3. Allocate 1 bit per `tracks_visited` dialogue node.
    let mut tracked_nodes = Vec::new();
    let mut tracked_node_index = HashMap::new();
    let mut visited_bits = Vec::new();
    for node in &prog.nodes {
        if node.tracks_visited {
            let idx = tracked_nodes.len();
            tracked_nodes.push(node.id);
            tracked_node_index.insert(node.id, idx);
            visited_bits.push(*next_bit);
            *next_bit += 1;
        }
    }

    // 4. Allocate 1 bit per `<<once>>` choice bit.
    let mut once_bits = Vec::with_capacity(prog.once_choice_count as usize);
    for _ in 0..prog.once_choice_count {
        once_bits.push(*next_bit);
        *next_bit += 1;
    }

    // 5. Allocate 8-bit saturating counter slots for `counts_visits` dialogue nodes.
    let mut counted_nodes = Vec::new();
    let mut counted_node_index = HashMap::new();
    let mut visit_count_slots = Vec::new();
    for node in &prog.nodes {
        if node.counts_visits {
            let idx = counted_nodes.len();
            counted_nodes.push(node.id);
            counted_node_index.insert(node.id, idx);
            let slot = alloc_slot(
                prog,
                &jaquay_ir::IrType::IntRange { lo: 0, hi: 255 },
                max_int_bits.max(8),
                next_bit,
            )?;
            visit_count_slots.push(slot);
        }
    }

    // 6. Collect any `old(var)` references inside dialogue nodes or `node.ensures`; allocate
    //    shadow slots only if at least one `Choice` pause exists (single-turn dialogues already
    //    have `old_vars == curr_vars`!).
    let mut entry_vars = Vec::new();
    let mut entry_var_slots = Vec::new();
    if !pause_points.is_empty() {
        let mut old_ids = BTreeSet::new();
        for node in &prog.nodes {
            if node.ambient {
                continue;
            }
            if let Some(ens) = &node.ensures {
                collect_old_vars(ens, &mut old_ids);
            }
            for instr in &node.instrs {
                match instr {
                    DialogueInstr::Line { interpolations, .. } => {
                        for ie in interpolations {
                            collect_old_vars(ie, &mut old_ids);
                        }
                    }
                    DialogueInstr::Set { expr, .. }
                    | DialogueInstr::JumpIfFalse { cond: expr, .. }
                    | DialogueInstr::Assert(expr)
                    | DialogueInstr::Assume(expr) => collect_old_vars(expr, &mut old_ids),
                    DialogueInstr::SetIndex { key, expr, .. } => {
                        collect_old_vars(key, &mut old_ids);
                        collect_old_vars(expr, &mut old_ids);
                    }
                    DialogueInstr::DoActionWith { args, .. } => {
                        for a in args {
                            collect_old_vars(a, &mut old_ids);
                        }
                    }
                    DialogueInstr::Emit { args, .. } => {
                        for a in args {
                            if let jaquay_ir::IrEmitArg::Expr { expr, .. } = a {
                                collect_old_vars(expr, &mut old_ids);
                            }
                        }
                    }
                    DialogueInstr::Choice { options } => {
                        for opt in options {
                            if let Some(c) = &opt.cond {
                                collect_old_vars(c, &mut old_ids);
                            }
                        }
                    }
                    DialogueInstr::Goto(_)
                    | DialogueInstr::JumpNode(_)
                    | DialogueInstr::DetourNode { .. }
                    | DialogueInstr::Return
                    | DialogueInstr::Stop
                    | DialogueInstr::DoAction(_)
                    | DialogueInstr::NondetBranch { .. }
                    | DialogueInstr::InlineCheck { .. }
                    | DialogueInstr::RecordMatchArm { .. }
                    | DialogueInstr::UncoveredMatch { .. }
                    | DialogueInstr::RecordInterjection { .. }
                    | DialogueInstr::RecordPassiveCheck { .. }
                    | DialogueInstr::GuardOnce { .. } => {}
                }
            }
        }
        for vid in old_ids {
            entry_vars.push(vid);
            let slot = alloc_slot(prog, &prog.vars[vid as usize].ty, max_int_bits, next_bit)?;
            entry_var_slots.push(slot);
        }
    }

    // 7. Allocate BDD slots for Red and White inline check locks (0 bits for Passive checks).
    let mut check_lock_slots = Vec::with_capacity(prog.inline_checks.len());
    for chk in &prog.inline_checks {
        match &chk.kind {
            IrInlineCheckKind::Passive => check_lock_slots.push(CheckLockBddSlot::Passive),
            IrInlineCheckKind::Red => {
                let status_slot =
                    alloc_slot(prog, &IrType::IntRange { lo: 0, hi: 2 }, max_int_bits, next_bit)?;
                check_lock_slots.push(CheckLockBddSlot::Red { status_slot });
            }
            IrInlineCheckKind::White {
                watermark,
                reopen_triggers,
            } => {
                let (wm_lo, wm_hi) = infer_int_expr_bounds(prog, watermark).ok_or_else(|| {
                    SymbolicError::Unsupported(format!(
                        "white check '{}' watermark expression cannot be statically bounded for ROBBD encoding",
                        chk.name
                    ))
                })?;
                let status_slot =
                    alloc_slot(prog, &IrType::IntRange { lo: 0, hi: 2 }, max_int_bits, next_bit)?;
                let wm_slot = alloc_slot(
                    prog,
                    &IrType::IntRange {
                        lo: wm_lo,
                        hi: wm_hi,
                    },
                    max_int_bits,
                    next_bit,
                )?;
                let mut bool_trigger_bits = Vec::new();
                let mut int_trigger_slots = Vec::new();
                for tr in reopen_triggers {
                    match tr {
                        IrReopenTrigger::Bool(_) => {
                            bool_trigger_bits.push(*next_bit);
                            *next_bit += 1;
                        }
                        IrReopenTrigger::Int(expr) => {
                            let (tlo, thi) = infer_int_expr_bounds(prog, expr).ok_or_else(|| {
                                SymbolicError::Unsupported(format!(
                                    "white check '{}' integer `reopen_on` expression cannot be statically bounded for ROBBD encoding",
                                    chk.name
                                ))
                            })?;
                            let tslot = alloc_slot(
                                prog,
                                &IrType::IntRange { lo: tlo, hi: thi },
                                max_int_bits,
                                next_bit,
                            )?;
                            int_trigger_slots.push((tslot, tlo, thi));
                        }
                    }
                }
                check_lock_slots.push(CheckLockBddSlot::White {
                    status_slot,
                    wm_slot,
                    wm_lo,
                    wm_hi,
                    bool_trigger_bits,
                    int_trigger_slots,
                });
            }
        }
    }

    // 8. Allocate `decreases:` measure shadow slots across Choice pause points (only when needed).
    let mut measure_slot = None;
    let mut saved_measure_slots = Vec::new();
    if let Some((mlo, mhi)) = measure_bounds {
        let any_paused_measure = pause_points
            .iter()
            .any(|pp| prog.nodes[pp.node_id as usize].decreases.is_some());
        if any_paused_measure {
            let slot = alloc_slot(
                prog,
                &IrType::IntRange { lo: mlo, hi: mhi },
                max_int_bits,
                next_bit,
            )?;
            measure_slot = Some((slot, mlo, mhi));
        }
        let mut max_saved_depth = 0usize;
        for pp in &pause_points {
            let callers = detour_stack_caller_nodes(pp.detour_stack);
            for (d, &cn) in callers.iter().enumerate() {
                if prog.nodes[cn as usize].decreases.is_some() {
                    max_saved_depth = max_saved_depth.max(d + 1);
                }
            }
        }
        for _ in 0..max_saved_depth {
            let slot = alloc_slot(
                prog,
                &IrType::IntRange { lo: mlo, hi: mhi },
                max_int_bits,
                next_bit,
            )?;
            saved_measure_slots.push((slot, mlo, mhi));
        }
    }

    Ok(DialogueBddLayout {
        pause_points,
        pause_index,
        dialogue_bits,
        tracked_nodes,
        tracked_node_index,
        visited_bits,
        once_bits,
        counted_nodes,
        counted_node_index,
        visit_count_slots,
        entry_vars,
        entry_var_slots,
        check_lock_slots,
        measure_slot,
        saved_measure_slots,
        measure_bounds,
    })
}

fn collect_old_vars(expr: &IrExpr, out: &mut BTreeSet<u16>) {
    expr.visit_preorder(|node| {
        if let IrExpr::OldVar(id) = node {
            out.insert(*id);
        }
    });
}

