//! JaquayScript Verified Kernel (`#![no_std]`, zero dependencies).
//!
//! `v1` contains the pure scalar Profile v1 primitives directly targeted by
//! official `google/anneal` (`cargo anneal verify --request anneal-request.json`).
//! This module adds thin ergonomic wrappers and multi-step helpers built directly
//! on top of `v1` so the model checker and generated game runtimes share exact
//! semantics (Hard-Core Invariant I1).

#![no_std]

pub mod v1;

pub use v1::*;

/// Checked bounded addition returning `None` if `a + b` overflows `i64` or
/// falls outside `[lo, hi]`.
pub fn checked_add_bounded(a: i64, b: i64, lo: i64, hi: i64) -> Option<i64> {
    if v1::checked_add_in_bounds(a, b, lo, hi) {
        Some(a + b)
    } else {
        None
    }
}

/// Checked bounded subtraction returning `None` if `a - b` overflows `i64` or
/// falls outside `[lo, hi]`.
pub fn checked_sub_bounded(a: i64, b: i64, lo: i64, hi: i64) -> Option<i64> {
    if v1::checked_sub_in_bounds(a, b, lo, hi) {
        Some(a - b)
    } else {
        None
    }
}

/// Checked bounded multiplication returning `None` on overflow or out-of-bounds.
pub fn checked_mul_bounded(a: i64, b: i64, lo: i64, hi: i64) -> Option<i64> {
    if v1::checked_mul_in_bounds(a, b, lo, hi) {
        Some(a * b)
    } else {
        None
    }
}

/// Checked bounded division returning `None` on division by zero, `i64::MIN / -1`,
/// or out-of-bounds result.
pub fn checked_div_bounded(a: i64, b: i64, lo: i64, hi: i64) -> Option<i64> {
    if lo > hi || !v1::checked_div_safe(a, b) {
        return None;
    }
    let q = a / b;
    if v1::in_bounds(q, lo, hi) {
        Some(q)
    } else {
        None
    }
}

/// Checked bounded remainder returning `None` on division by zero, `i64::MIN % -1`,
/// or out-of-bounds result.
pub fn checked_rem_bounded(a: i64, b: i64, lo: i64, hi: i64) -> Option<i64> {
    if lo > hi || !v1::checked_div_safe(a, b) {
        return None;
    }
    let r = a % b;
    if v1::in_bounds(r, lo, hi) {
        Some(r)
    } else {
        None
    }
}

/// Cardinality of a 64-element finite bitset.
pub fn bitset_card(set: u64) -> u32 {
    set.count_ones()
}

/// Canonical 64-region BFS reachability over an open-adjacency table `adj`,
/// stepping exclusively via `v1::nav_frontier_step`.
pub fn nav_reachable_mask(start: u32, adj: &[u64]) -> u64 {
    if start >= 64 || (start as usize) >= adj.len() {
        return 0;
    }
    let mut visited = v1::bitset_bit(start);
    let mut frontier = visited;
    while frontier != 0 {
        let mut next_neighbors = 0u64;
        let mut f = frontier;
        while f != 0 {
            let r = f.trailing_zeros();
            f &= f - 1;
            if (r as usize) < adj.len() {
                next_neighbors |= adj[r as usize];
            }
        }
        let expanded = v1::nav_frontier_step(visited, next_neighbors);
        frontier = v1::bitset_diff(expanded, visited);
        visited = expanded;
    }
    visited
}

/// Canonical return address encoding for the 15-bit packed detour stack:
/// 8-bit `node_id` (up to 256 dialogue nodes) + 7-bit `stmt_idx` (up to 128 statements).
pub fn encode_ret_addr(node_id: u16, stmt_idx: u16) -> Option<u64> {
    if v1::ret_addr_valid(node_id, stmt_idx) {
        Some(v1::encode_ret_addr_raw(node_id, stmt_idx))
    } else {
        None
    }
}

/// Decodes a 15-bit return address back into `(node_id, stmt_idx)`.
pub fn decode_ret_addr(ret_addr: u64) -> (u16, u16) {
    (
        v1::decode_ret_addr_node(ret_addr),
        v1::decode_ret_addr_stmt(ret_addr),
    )
}

/// Structured verdict returned by the Anneal-verified exact rational interval threshold checkers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RatIntervalVerdict {
    Invalid,
    Pass,
    Fail,
    Inconclusive,
}

impl RatIntervalVerdict {
    #[inline]
    pub const fn from_u32(code: u32) -> Self {
        match code {
            v1::RAT_VERDICT_PASS => Self::Pass,
            v1::RAT_VERDICT_FAIL => Self::Fail,
            v1::RAT_VERDICT_INCONCLUSIVE => Self::Inconclusive,
            _ => Self::Invalid,
        }
    }
}

/// Exact sound interval verdict for `prob >= t_n/t_d`, delegating directly to `v1::rat_interval_ge_verdict_u64`.
#[inline]
pub fn rat_interval_ge_verdict(
    lo_n: u64,
    lo_d: u64,
    hi_n: u64,
    hi_d: u64,
    t_n: u64,
    t_d: u64,
) -> RatIntervalVerdict {
    RatIntervalVerdict::from_u32(v1::rat_interval_ge_verdict_u64(
        lo_n, lo_d, hi_n, hi_d, t_n, t_d,
    ))
}

/// Exact sound interval verdict for `prob <= t_n/t_d`, delegating directly to `v1::rat_interval_le_verdict_u64`.
#[inline]
pub fn rat_interval_le_verdict(
    lo_n: u64,
    lo_d: u64,
    hi_n: u64,
    hi_d: u64,
    t_n: u64,
    t_d: u64,
) -> RatIntervalVerdict {
    RatIntervalVerdict::from_u32(v1::rat_interval_le_verdict_u64(
        lo_n, lo_d, hi_n, hi_d, t_n, t_d,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn bitset_algebra_laws(a: u64, b: u64, c: u64, idx in 0u32..80u32) {
            // Commutativity and associativity
            prop_assert_eq!(bitset_union(a, b), bitset_union(b, a));
            prop_assert_eq!(bitset_intersect(a, b), bitset_intersect(b, a));
            prop_assert_eq!(bitset_union(bitset_union(a, b), c), bitset_union(a, bitset_union(b, c)));
            // Subset reflexivity and union monotonicity
            prop_assert!(bitset_subset(a, a));
            prop_assert!(bitset_subset(a, bitset_union(a, b)));
            prop_assert!(bitset_subset(bitset_intersect(a, b), a));
            prop_assert!(bitset_subset(bitset_diff(a, b), a));
            // Insert / remove / contains semantics
            if idx < 64 {
                let inserted = bitset_insert(a, idx);
                prop_assert!(bitset_contains(inserted, idx));
                let removed = bitset_remove(inserted, idx);
                prop_assert!(!bitset_contains(removed, idx));
            } else {
                prop_assert!(!bitset_contains(a, idx));
                prop_assert_eq!(bitset_insert(a, idx), a);
                prop_assert_eq!(bitset_remove(a, idx), a);
            }
        }

        #[test]
        fn frame_law_always_holds_for_masked_update(pre: u64, next: u64, mask: u64) {
            let post = apply_masked_update(pre, next, mask);
            prop_assert!(frame_preserved(pre, post, mask));
            // Any bit outside mask MUST match pre
            prop_assert_eq!(post & !mask, pre & !mask);
            // Any bit inside mask MUST match next
            prop_assert_eq!(post & mask, next & mask);
        }

        #[test]
        fn checked_add_and_sub_match_i128_oracle(
            a: i64,
            b: i64,
            lo in -1_000_000i64..=1_000_000i64,
            span in 0i64..=1_000_000i64,
        ) {
            let hi = lo + span;
            let exact_add = (a as i128) + (b as i128);
            let expected_add = if exact_add >= (lo as i128) && exact_add <= (hi as i128) {
                Some(exact_add as i64)
            } else {
                None
            };
            prop_assert_eq!(checked_add_bounded(a, b, lo, hi), expected_add);

            let clamped_add = exact_add.clamp(lo as i128, hi as i128) as i64;
            prop_assert_eq!(sat_add_bounded(a, b, lo, hi), clamped_add);

            let exact_sub = (a as i128) - (b as i128);
            let expected_sub = if exact_sub >= (lo as i128) && exact_sub <= (hi as i128) {
                Some(exact_sub as i64)
            } else {
                None
            };
            prop_assert_eq!(checked_sub_bounded(a, b, lo, hi), expected_sub);

            let clamped_sub = exact_sub.clamp(lo as i128, hi as i128) as i64;
            prop_assert_eq!(sat_sub_bounded(a, b, lo, hi), clamped_sub);
        }

        #[test]
        fn detour_stack_push_pop_exact_roundtrip(
            addrs in prop::collection::vec(0u64..=RET_ADDR_MASK, 0..=4)
        ) {
            let mut s = 0u64;
            let mut history = [0u64; 5];
            for (i, &addr) in addrs.iter().enumerate() {
                history[i] = s;
                prop_assert!(detour_can_push(s));
                s = detour_push_packed(s, addr);
                prop_assert_eq!(detour_depth(s), (i + 1) as u64);
                prop_assert_eq!(detour_top_packed(s), addr);
            }
            if addrs.len() == 4 {
                prop_assert!(!detour_can_push(s));
                // Overflow push is a safe no-op
                prop_assert_eq!(detour_push_packed(s, 0x1234), s);
            }
            for i in (0..addrs.len()).rev() {
                prop_assert_eq!(detour_top_packed(s), addrs[i]);
                s = detour_pop_packed(s);
                prop_assert_eq!(s, history[i]);
            }
            prop_assert_eq!(detour_depth(s), 0);
            prop_assert_eq!(detour_pop_packed(s), 0);
        }

        #[test]
        fn ret_addr_roundtrip(node_id in 0u16..256u16, stmt_idx in 0u16..128u16) {
            prop_assert!(ret_addr_valid(node_id, stmt_idx));
            let enc = encode_ret_addr(node_id, stmt_idx).unwrap();
            prop_assert!(enc <= RET_ADDR_MASK);
            prop_assert_eq!(enc, encode_ret_addr_raw(node_id, stmt_idx));
            prop_assert_eq!(decode_ret_addr(enc), (node_id, stmt_idx));
        }

        #[test]
        fn ret_addr_reverse_roundtrip(raw: u64) {
            let (node_id, stmt_idx) = decode_ret_addr(raw);
            prop_assert!(ret_addr_valid(node_id, stmt_idx));
            prop_assert_eq!(encode_ret_addr_raw(node_id, stmt_idx), raw & RET_ADDR_MASK);
        }

        #[test]
        fn checked_mul_matches_i128_oracle(
            a: i64,
            b: i64,
            lo in -1_000_000i64..=1_000_000i64,
            span in 0i64..=1_000_000i64,
        ) {
            let hi = lo + span;
            let exact = (a as i128) * (b as i128);
            let fits_i64 = exact >= (i64::MIN as i128) && exact <= (i64::MAX as i128);
            prop_assert_eq!(checked_mul_safe(a, b), fits_i64);
            let fits_range = exact >= (lo as i128) && exact <= (hi as i128);
            prop_assert_eq!(checked_mul_in_bounds(a, b, lo, hi), fits_range);
            prop_assert_eq!(
                checked_mul_bounded(a, b, lo, hi),
                if fits_range { Some(exact as i64) } else { None }
            );
        }

        #[test]
        fn bitset256_primitives_match_bool_array_oracle(
            p0: u64, p1: u64, p2: u64, p3: u64,
            q0: u64, q1: u64, q2: u64, q3: u64,
            m0: u64, m1: u64, m2: u64, m3: u64,
            idx in 0u32..300u32,
        ) {
            let pw = [p0, p1, p2, p3];
            let qw = [q0, q1, q2, q3];
            let mw = [m0, m1, m2, m3];
            let bit_of = |w: [u64; 4], i: u32| -> bool {
                i < 256 && ((w[(i / 64) as usize] >> (i % 64)) & 1) != 0
            };
            prop_assert_eq!(bitset256_is_empty(p0, p1, p2, p3), (0..256).all(|i| !bit_of(pw, i)));
            prop_assert_eq!(bitset256_contains(p0, p1, p2, p3, idx), bit_of(pw, idx));
            prop_assert_eq!(
                bitset256_subset(p0, p1, p2, p3, q0, q1, q2, q3),
                (0..256).all(|i| !bit_of(pw, i) || bit_of(qw, i))
            );
            prop_assert_eq!(
                bitset256_intersects(p0, p1, p2, p3, q0, q1, q2, q3),
                (0..256).any(|i| bit_of(pw, i) && bit_of(qw, i))
            );
            prop_assert_eq!(
                bitset256_frame_preserved(p0, p1, p2, p3, q0, q1, q2, q3, m0, m1, m2, m3),
                (0..256).all(|i| bit_of(mw, i) || bit_of(pw, i) == bit_of(qw, i))
            );
        }

        #[test]
        fn rat_u64_and_interval_verdicts_match_u128_oracle(
            n1: u64, d1 in 0u64..=u64::MAX,
            n2: u64, d2 in 0u64..=u64::MAX,
            tn: u64, td in 1u64..=u64::MAX,
        ) {
            prop_assert_eq!(rat_u64_in_unit(n1, d1), d1 != 0 && n1 <= d1);
            let lhs = (n1 as u128) * (d2 as u128);
            let rhs = (n2 as u128) * (d1 as u128);
            prop_assert_eq!(rat_u64_le(n1, d1, n2, d2), d1 != 0 && d2 != 0 && lhs <= rhs);
            prop_assert_eq!(rat_u64_lt(n1, d1, n2, d2), d1 != 0 && d2 != 0 && lhs < rhs);
            prop_assert_eq!(rat_u64_eq(n1, d1, n2, d2), d1 != 0 && d2 != 0 && lhs == rhs);

            let valid = d1 != 0 && d2 != 0 && n1 <= d1 && n2 <= d2 && lhs <= rhs;
            prop_assert_eq!(rat_interval_valid_u64(n1, d1, n2, d2), valid);

            let ge = rat_interval_ge_verdict(n1, d1, n2, d2, tn, td);
            let le = rat_interval_le_verdict(n1, d1, n2, d2, tn, td);
            if !valid {
                prop_assert_eq!(ge, RatIntervalVerdict::Invalid);
                prop_assert_eq!(le, RatIntervalVerdict::Invalid);
            } else {
                let lo_ge_t = (tn as u128) * (d1 as u128) <= (n1 as u128) * (td as u128);
                let hi_lt_t = (n2 as u128) * (td as u128) < (tn as u128) * (d2 as u128);
                let expected_ge = if lo_ge_t {
                    RatIntervalVerdict::Pass
                } else if hi_lt_t {
                    RatIntervalVerdict::Fail
                } else {
                    RatIntervalVerdict::Inconclusive
                };
                prop_assert_eq!(ge, expected_ge);

                let hi_le_t = (n2 as u128) * (td as u128) <= (tn as u128) * (d2 as u128);
                let lo_gt_t = (tn as u128) * (d1 as u128) < (n1 as u128) * (td as u128);
                let expected_le = if hi_le_t {
                    RatIntervalVerdict::Pass
                } else if lo_gt_t {
                    RatIntervalVerdict::Fail
                } else {
                    RatIntervalVerdict::Inconclusive
                };
                prop_assert_eq!(le, expected_le);
            }
        }

        #[test]
        fn nav_reachability_is_reflexive_and_transitive(
            edges in prop::collection::vec(0u64..256u64, 8..=8),
            start in 0u32..8u32,
            mid in 0u32..8u32,
            end in 0u32..8u32,
        ) {
            let from_start = nav_reachable_mask(start, &edges);
            prop_assert!(bitset_contains(from_start, start));
            if bitset_contains(from_start, mid) {
                let from_mid = nav_reachable_mask(mid, &edges);
                if bitset_contains(from_mid, end) {
                    prop_assert!(bitset_contains(from_start, end));
                }
            }
        }
    }

    #[test]
    fn adversarial_i64_extremes() {
        assert!(!checked_add_safe(i64::MAX, 1));
        assert!(!checked_add_safe(i64::MIN, -1));
        assert!(checked_add_safe(i64::MAX, i64::MIN));
        assert!(!checked_sub_safe(i64::MIN, 1));
        assert!(!checked_sub_safe(i64::MAX, -1));
        assert!(!checked_sub_safe(0, i64::MIN));
        assert!(checked_sub_safe(-1, i64::MIN));
        assert!(!checked_div_safe(i64::MIN, -1));
        assert!(!checked_div_safe(42, 0));
        assert_eq!(sat_add_bounded(i64::MAX, i64::MAX, 0, 100), 100);
        assert_eq!(sat_add_bounded(i64::MIN, i64::MIN, 0, 100), 0);
        assert_eq!(sat_sub_bounded(i64::MIN, i64::MAX, 0, 100), 0);
        assert_eq!(sat_sub_bounded(i64::MAX, i64::MIN, 0, 100), 100);

        // Checked multiplication & inverted bounds extremes
        assert!(!checked_mul_safe(i64::MIN, -1));
        assert!(checked_mul_safe(i64::MIN, 1));
        assert!(!checked_mul_safe(i64::MAX, 2));
        assert!(!checked_mul_safe(i64::MAX, i64::MAX));
        assert!(!checked_mul_in_bounds(1, 1, 10, 5)); // lo > hi
        assert!(!checked_add_in_bounds(1, 1, 10, 5));
        assert!(!checked_sub_in_bounds(1, 1, 10, 5));
        assert_eq!(checked_mul_bounded(i64::MIN, -1, i64::MIN, i64::MAX), None);
        assert_eq!(checked_mul_bounded(i64::MIN, 1, i64::MIN, i64::MAX), Some(i64::MIN));

        // Return address boundaries
        assert!(ret_addr_valid(255, 127));
        assert!(!ret_addr_valid(256, 0));
        assert!(!ret_addr_valid(0, 128));
        assert_eq!(encode_ret_addr(256, 0), None);
        assert_eq!(encode_ret_addr(0, 128), None);

        // BitSet256 word boundary indices
        assert!(bitset256_contains(1, 0, 0, 0, 0));
        assert!(bitset256_contains(1u64 << 63, 0, 0, 0, 63));
        assert!(bitset256_contains(0, 1, 0, 0, 64));
        assert!(bitset256_contains(0, 0, 1, 0, 128));
        assert!(bitset256_contains(0, 0, 0, 1, 192));
        assert!(bitset256_contains(0, 0, 0, 1u64 << 63, 255));
        assert!(!bitset256_contains(u64::MAX, u64::MAX, u64::MAX, u64::MAX, 256));
        assert!(!bitset256_contains(u64::MAX, u64::MAX, u64::MAX, u64::MAX, u32::MAX));

        // Exact rational & interval extremes (including u64::MAX cross-products)
        assert!(!rat_u64_in_unit(0, 0));
        assert!(!rat_u64_le(1, 0, 1, 1));
        assert!(!rat_u64_lt(1, 1, 1, 0));
        assert!(!rat_u64_eq(0, 0, 0, 0));
        assert!(rat_u64_eq(u64::MAX, u64::MAX, 1, 1));
        assert!(rat_u64_lt(u64::MAX - 1, u64::MAX, 1, 1));
        assert_eq!(
            rat_interval_ge_verdict(1, 3, 1, 2, 1, 3),
            RatIntervalVerdict::Pass
        );
        assert_eq!(
            rat_interval_ge_verdict(1, 4, 1, 3, 1, 2),
            RatIntervalVerdict::Fail
        );
        assert_eq!(
            rat_interval_ge_verdict(1, 4, 1, 2, 1, 3),
            RatIntervalVerdict::Inconclusive
        );
        assert_eq!(
            rat_interval_le_verdict(1, 4, 1, 3, 1, 3),
            RatIntervalVerdict::Pass
        );
        assert_eq!(
            rat_interval_le_verdict(2, 3, 3, 4, 1, 2),
            RatIntervalVerdict::Fail
        );
        assert_eq!(
            rat_interval_le_verdict(1, 4, 3, 4, 1, 2),
            RatIntervalVerdict::Inconclusive
        );
        assert_eq!(
            rat_interval_ge_verdict(3, 4, 1, 4, 1, 2),
            RatIntervalVerdict::Invalid
        );
        assert_eq!(
            rat_interval_le_verdict(1, 4, 1, 2, 1, 0),
            RatIntervalVerdict::Invalid
        );
    }
}
