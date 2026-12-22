//! Anneal Profile v1 verified scalar kernel (`#![no_std]`, zero dependencies).
//!
//! Every function in this module is:
//! - pointer-free and allocation-free (pure scalar `u64` / `i64` / `u32` / `bool`),
//! - acyclic and free of returning function calls,
//! - total (no panics, no division-by-zero, no shift-overflow, no signed overflow UB).
//!
//! This file is simultaneously compiled into `jaquay-kernel` for runtime and
//! model-checker execution AND captured directly by `google/anneal` via
//! `anneal-request.json`.

pub const MAX_DETOUR_DEPTH: u64 = 4;
pub const RET_ADDR_MASK: u64 = 0x7FFF;

/// Single-bit mask for an index in `0..64`, or `0` if out of range.
pub fn bitset_bit(idx: u32) -> u64 {
    if idx < 64 {
        1u64 << idx
    } else {
        0u64
    }
}

/// Returns `true` iff `idx < 64` and bit `idx` is set in `set`.
pub fn bitset_contains(set: u64, idx: u32) -> bool {
    if idx < 64 {
        ((set >> idx) & 1u64) != 0u64
    } else {
        false
    }
}

/// Inserts `idx` into `set` when `idx < 64`; otherwise leaves `set` unchanged.
pub fn bitset_insert(set: u64, idx: u32) -> u64 {
    if idx < 64 {
        set | (1u64 << idx)
    } else {
        set
    }
}

/// Removes `idx` from `set` when `idx < 64`; otherwise leaves `set` unchanged.
pub fn bitset_remove(set: u64, idx: u32) -> u64 {
    if idx < 64 {
        set & !(1u64 << idx)
    } else {
        set
    }
}

/// Finite set union (`a ∪ b`).
pub fn bitset_union(a: u64, b: u64) -> u64 {
    a | b
}

/// Finite set intersection (`a ∩ b`).
pub fn bitset_intersect(a: u64, b: u64) -> u64 {
    a & b
}

/// Finite set difference (`a \ b`).
pub fn bitset_diff(a: u64, b: u64) -> u64 {
    a & !b
}

/// Returns `true` iff `a ⊆ b`.
pub fn bitset_subset(a: u64, b: u64) -> bool {
    (a & !b) == 0u64
}

/// Hard-Core Invariant I3 (Frame Preservation Law):
/// Returns `true` iff `pre` and `post` differ ONLY on bits allowed by `allowed_mask`.
pub fn frame_preserved(pre: u64, post: u64, allowed_mask: u64) -> bool {
    ((pre ^ post) & !allowed_mask) == 0u64
}

/// Projects `next` onto `allowed_mask`, preserving all bits of `pre` outside `allowed_mask`.
pub fn apply_masked_update(pre: u64, next: u64, allowed_mask: u64) -> u64 {
    (pre & !allowed_mask) | (next & allowed_mask)
}

/// Returns `true` iff `lo <= val <= hi`.
pub fn in_bounds(val: i64, lo: i64, hi: i64) -> bool {
    val >= lo && val <= hi
}

/// Total clamp into `[lo, hi]` (returns `lo` if `lo > hi`).
pub fn clamp_i64(val: i64, lo: i64, hi: i64) -> i64 {
    if lo > hi {
        lo
    } else if val < lo {
        lo
    } else if val > hi {
        hi
    } else {
        val
    }
}

/// Returns `true` iff `a + b` does not overflow signed 64-bit arithmetic.
pub fn checked_add_safe(a: i64, b: i64) -> bool {
    if b > 0 {
        a <= i64::MAX - b
    } else if b < 0 {
        a >= i64::MIN - b
    } else {
        true
    }
}

/// Returns `true` iff `a - b` does not overflow signed 64-bit arithmetic.
pub fn checked_sub_safe(a: i64, b: i64) -> bool {
    if b > 0 {
        a >= i64::MIN + b
    } else if b < 0 {
        a <= i64::MAX + b
    } else {
        true
    }
}

/// Returns `true` iff `a / b` and `a % b` cannot trap or overflow signed 64-bit arithmetic.
pub fn checked_div_safe(a: i64, b: i64) -> bool {
    b != 0 && !(a == i64::MIN && b == -1)
}

/// Overflow-free bounded saturating addition (`+|`) clamped to `[lo, hi]`.
pub fn sat_add_bounded(a: i64, b: i64, lo: i64, hi: i64) -> i64 {
    if lo > hi {
        return lo;
    }
    if b > 0 && a > i64::MAX - b {
        return hi;
    }
    if b < 0 && a < i64::MIN - b {
        return lo;
    }
    let sum = a + b;
    if sum < lo {
        lo
    } else if sum > hi {
        hi
    } else {
        sum
    }
}

/// Overflow-free bounded saturating subtraction (`-|`) clamped to `[lo, hi]`.
pub fn sat_sub_bounded(a: i64, b: i64, lo: i64, hi: i64) -> i64 {
    if lo > hi {
        return lo;
    }
    if b > 0 && a < i64::MIN + b {
        return lo;
    }
    if b < 0 && a > i64::MAX + b {
        return hi;
    }
    let diff = a - b;
    if diff < lo {
        lo
    } else if diff > hi {
        hi
    } else {
        diff
    }
}

/// Current depth of a packed 4-slot dialogue detour call stack (`0..=4`).
pub fn detour_depth(stack: u64) -> u64 {
    stack & 0xFu64
}

/// Returns `true` iff another dialogue `<<detour>>` frame fits on the bounded stack.
pub fn detour_can_push(stack: u64) -> bool {
    (stack & 0xFu64) < MAX_DETOUR_DEPTH
}

/// Pushes a 15-bit return address onto a packed 4-slot detour stack.
/// If the stack is already full (`depth >= 4`), returns `stack` unchanged.
pub fn detour_push_packed(stack: u64, ret_addr: u64) -> u64 {
    let depth = stack & 0xFu64;
    let payload = ret_addr & RET_ADDR_MASK;
    if depth == 0 {
        let cleared = stack & !(RET_ADDR_MASK << 4) & !0xFu64;
        cleared | (payload << 4) | 1u64
    } else if depth == 1 {
        let cleared = stack & !(RET_ADDR_MASK << 19) & !0xFu64;
        cleared | (payload << 19) | 2u64
    } else if depth == 2 {
        let cleared = stack & !(RET_ADDR_MASK << 34) & !0xFu64;
        cleared | (payload << 34) | 3u64
    } else if depth == 3 {
        let cleared = stack & !(RET_ADDR_MASK << 49) & !0xFu64;
        cleared | (payload << 49) | 4u64
    } else {
        stack
    }
}

/// Reads the top 15-bit return address of a non-empty packed detour stack, or `0` if empty.
pub fn detour_top_packed(stack: u64) -> u64 {
    let depth = stack & 0xFu64;
    if depth == 1 {
        (stack >> 4) & RET_ADDR_MASK
    } else if depth == 2 {
        (stack >> 19) & RET_ADDR_MASK
    } else if depth == 3 {
        (stack >> 34) & RET_ADDR_MASK
    } else if depth == 4 {
        (stack >> 49) & RET_ADDR_MASK
    } else {
        0u64
    }
}

/// Pops the top slot of a packed detour stack, zeroing the popped slot so
/// `detour_pop_packed(detour_push_packed(s, addr)) == s` on canonical stacks.
pub fn detour_pop_packed(stack: u64) -> u64 {
    let depth = stack & 0xFu64;
    if depth == 1 {
        (stack & !(RET_ADDR_MASK << 4) & !0xFu64) | 0u64
    } else if depth == 2 {
        (stack & !(RET_ADDR_MASK << 19) & !0xFu64) | 1u64
    } else if depth == 3 {
        (stack & !(RET_ADDR_MASK << 34) & !0xFu64) | 2u64
    } else if depth == 4 {
        (stack & !(RET_ADDR_MASK << 49) & !0xFu64) | 3u64
    } else {
        stack
    }
}

/// Returns `true` iff a single NavMap step from `from_region` to `to_region`
/// is permitted under the open-neighbor bitmask of `from_region`.
pub fn nav_can_step(from_region: u32, to_region: u32, open_neighbors_mask: u64) -> bool {
    if from_region < 64 && to_region < 64 {
        ((open_neighbors_mask >> to_region) & 1u64) != 0u64
    } else {
        false
    }
}

/// Advances a NavMap reachability frontier mask by unioning newly reachable neighbors.
pub fn nav_frontier_step(visited_mask: u64, open_neighbors_mask: u64) -> u64 {
    visited_mask | open_neighbors_mask
}

// ---------------------------------------------------------------------------
// Extended Anneal Profile v1 primitives (proofs/jaquay-kernel/requests/extended_v1.json)
// ---------------------------------------------------------------------------

pub const RAT_VERDICT_INVALID: u32 = 0;
pub const RAT_VERDICT_PASS: u32 = 1;
pub const RAT_VERDICT_FAIL: u32 = 2;
pub const RAT_VERDICT_INCONCLUSIVE: u32 = 3;

/// Returns `true` iff `(node_id, stmt_idx)` fits in the 15-bit packed return address
/// format (8-bit `node_id < 256` and 7-bit `stmt_idx < 128`).
pub fn ret_addr_valid(node_id: u16, stmt_idx: u16) -> bool {
    node_id < 256u16 && stmt_idx < 128u16
}

/// Encodes `(node_id & 0xFF, stmt_idx & 0x7F)` into a 15-bit return address word (`<= 0x7FFF`).
pub fn encode_ret_addr_raw(node_id: u16, stmt_idx: u16) -> u64 {
    (((node_id & 0xFFu16) as u64) << 7u32) | ((stmt_idx & 0x7Fu16) as u64)
}

/// Decodes the 8-bit `node_id` (`0..256`) from a 15-bit return address word.
pub fn decode_ret_addr_node(ret_addr: u64) -> u16 {
    (((ret_addr & RET_ADDR_MASK) >> 7u32) & 0xFFu64) as u16
}

/// Decodes the 7-bit `stmt_idx` (`0..128`) from a 15-bit return address word.
pub fn decode_ret_addr_stmt(ret_addr: u64) -> u16 {
    (ret_addr & 0x7Fu64) as u16
}

/// Returns `true` iff `a * b` does not overflow signed 64-bit arithmetic.
/// Widening `i64 -> i128` is strictly overflow-free (`|a * b| <= 2^126 < 2^127`).
pub fn checked_mul_safe(a: i64, b: i64) -> bool {
    let prod = (a as i128) * (b as i128);
    prod >= (i64::MIN as i128) && prod <= (i64::MAX as i128)
}

/// Returns `true` iff `lo <= hi` and exact mathematical `a * b` lies in `[lo, hi]`.
pub fn checked_mul_in_bounds(a: i64, b: i64, lo: i64, hi: i64) -> bool {
    if lo > hi {
        false
    } else {
        let prod = (a as i128) * (b as i128);
        prod >= (lo as i128) && prod <= (hi as i128)
    }
}

/// Returns `true` iff `lo <= hi` and exact mathematical `a + b` lies in `[lo, hi]`.
pub fn checked_add_in_bounds(a: i64, b: i64, lo: i64, hi: i64) -> bool {
    if lo > hi {
        false
    } else {
        let sum = (a as i128) + (b as i128);
        sum >= (lo as i128) && sum <= (hi as i128)
    }
}

/// Returns `true` iff `lo <= hi` and exact mathematical `a - b` lies in `[lo, hi]`.
pub fn checked_sub_in_bounds(a: i64, b: i64, lo: i64, hi: i64) -> bool {
    if lo > hi {
        false
    } else {
        let diff = (a as i128) - (b as i128);
        diff >= (lo as i128) && diff <= (hi as i128)
    }
}

/// Returns `true` iff all 256 bits of a 4-word `BitSet256` are zero.
pub fn bitset256_is_empty(w0: u64, w1: u64, w2: u64, w3: u64) -> bool {
    (w0 | w1 | w2 | w3) == 0u64
}

/// Returns `true` iff `idx < 256` and bit `idx` is set across the 4-word `BitSet256`.
pub fn bitset256_contains(w0: u64, w1: u64, w2: u64, w3: u64, idx: u32) -> bool {
    if idx < 64u32 {
        ((w0 >> idx) & 1u64) != 0u64
    } else if idx < 128u32 {
        ((w1 >> (idx - 64u32)) & 1u64) != 0u64
    } else if idx < 192u32 {
        ((w2 >> (idx - 128u32)) & 1u64) != 0u64
    } else if idx < 256u32 {
        ((w3 >> (idx - 192u32)) & 1u64) != 0u64
    } else {
        false
    }
}

/// Returns `true` iff 4-word `BitSet256` `a ⊆ b`.
#[allow(clippy::too_many_arguments)]
pub fn bitset256_subset(
    a0: u64,
    a1: u64,
    a2: u64,
    a3: u64,
    b0: u64,
    b1: u64,
    b2: u64,
    b3: u64,
) -> bool {
    ((a0 & !b0) | (a1 & !b1) | (a2 & !b2) | (a3 & !b3)) == 0u64
}

/// Returns `true` iff 4-word `BitSet256` `a ∩ b ≠ ∅`.
#[allow(clippy::too_many_arguments)]
pub fn bitset256_intersects(
    a0: u64,
    a1: u64,
    a2: u64,
    a3: u64,
    b0: u64,
    b1: u64,
    b2: u64,
    b3: u64,
) -> bool {
    ((a0 & b0) | (a1 & b1) | (a2 & b2) | (a3 & b3)) != 0u64
}

/// Hard-Core Invariant I3 at full 256-bit width:
/// Returns `true` iff `p` and `q` differ ONLY on bits allowed by mask `m`.
#[allow(clippy::too_many_arguments)]
pub fn bitset256_frame_preserved(
    p0: u64,
    p1: u64,
    p2: u64,
    p3: u64,
    q0: u64,
    q1: u64,
    q2: u64,
    q3: u64,
    m0: u64,
    m1: u64,
    m2: u64,
    m3: u64,
) -> bool {
    (((p0 ^ q0) & !m0) | ((p1 ^ q1) & !m1) | ((p2 ^ q2) & !m2) | ((p3 ^ q3) & !m3)) == 0u64
}

/// Returns `true` iff `den > 0` and `0 <= num/den <= 1`.
pub fn rat_u64_in_unit(num: u64, den: u64) -> bool {
    den != 0u64 && num <= den
}

/// Exact overflow-free rational ordering `n1/d1 <= n2/d2` for non-negative `u64` fractions.
/// Fails closed (`false`) if either denominator is zero.
pub fn rat_u64_le(n1: u64, d1: u64, n2: u64, d2: u64) -> bool {
    if d1 == 0u64 || d2 == 0u64 {
        false
    } else {
        (n1 as u128) * (d2 as u128) <= (n2 as u128) * (d1 as u128)
    }
}

/// Exact overflow-free strict rational ordering `n1/d1 < n2/d2` for non-negative `u64` fractions.
/// Fails closed (`false`) if either denominator is zero.
pub fn rat_u64_lt(n1: u64, d1: u64, n2: u64, d2: u64) -> bool {
    if d1 == 0u64 || d2 == 0u64 {
        false
    } else {
        (n1 as u128) * (d2 as u128) < (n2 as u128) * (d1 as u128)
    }
}

/// Exact overflow-free rational equality `n1/d1 == n2/d2` for non-negative `u64` fractions.
/// Fails closed (`false`) if either denominator is zero.
pub fn rat_u64_eq(n1: u64, d1: u64, n2: u64, d2: u64) -> bool {
    if d1 == 0u64 || d2 == 0u64 {
        false
    } else {
        (n1 as u128) * (d2 as u128) == (n2 as u128) * (d1 as u128)
    }
}

/// Returns `true` iff `[lo_n/lo_d, hi_n/hi_d]` is a valid probability interval `0 <= lo <= hi <= 1`.
pub fn rat_interval_valid_u64(lo_n: u64, lo_d: u64, hi_n: u64, hi_d: u64) -> bool {
    if lo_d == 0u64 || hi_d == 0u64 {
        false
    } else {
        lo_n <= lo_d
            && hi_n <= hi_d
            && (lo_n as u128) * (hi_d as u128) <= (hi_n as u128) * (lo_d as u128)
    }
}

/// Exact sound interval verdict for `prob >= t_n/t_d` over `[lo_n/lo_d, hi_n/hi_d] ⊆ [0, 1]`.
/// Returns `0` (`Invalid`), `1` (`Pass`: `lo >= t`), `2` (`Fail`: `hi < t`), or `3` (`Inconclusive`).
pub fn rat_interval_ge_verdict_u64(
    lo_n: u64,
    lo_d: u64,
    hi_n: u64,
    hi_d: u64,
    t_n: u64,
    t_d: u64,
) -> u32 {
    if lo_d == 0u64 || hi_d == 0u64 || t_d == 0u64 {
        RAT_VERDICT_INVALID
    } else if lo_n > lo_d
        || hi_n > hi_d
        || (lo_n as u128) * (hi_d as u128) > (hi_n as u128) * (lo_d as u128)
    {
        RAT_VERDICT_INVALID
    } else if (t_n as u128) * (lo_d as u128) <= (lo_n as u128) * (t_d as u128) {
        RAT_VERDICT_PASS
    } else if (hi_n as u128) * (t_d as u128) < (t_n as u128) * (hi_d as u128) {
        RAT_VERDICT_FAIL
    } else {
        RAT_VERDICT_INCONCLUSIVE
    }
}

/// Exact sound interval verdict for `prob <= t_n/t_d` over `[lo_n/lo_d, hi_n/hi_d] ⊆ [0, 1]`.
/// Returns `0` (`Invalid`), `1` (`Pass`: `hi <= t`), `2` (`Fail`: `lo > t`), or `3` (`Inconclusive`).
pub fn rat_interval_le_verdict_u64(
    lo_n: u64,
    lo_d: u64,
    hi_n: u64,
    hi_d: u64,
    t_n: u64,
    t_d: u64,
) -> u32 {
    if lo_d == 0u64 || hi_d == 0u64 || t_d == 0u64 {
        RAT_VERDICT_INVALID
    } else if lo_n > lo_d
        || hi_n > hi_d
        || (lo_n as u128) * (hi_d as u128) > (hi_n as u128) * (lo_d as u128)
    {
        RAT_VERDICT_INVALID
    } else if (hi_n as u128) * (t_d as u128) <= (t_n as u128) * (hi_d as u128) {
        RAT_VERDICT_PASS
    } else if (t_n as u128) * (lo_d as u128) < (lo_n as u128) * (t_d as u128) {
        RAT_VERDICT_FAIL
    } else {
        RAT_VERDICT_INCONCLUSIVE
    }
}
