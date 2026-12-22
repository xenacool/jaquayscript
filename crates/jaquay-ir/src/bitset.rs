//! Fixed-width 256-bit finite set / mask composing the Anneal-verified `jaquay_kernel::v1`
//! 64-bit word primitives without modifying `jaquay-kernel`.

use jaquay_kernel::v1;
use serde::{Deserialize, Serialize};
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, Not};

/// Maximum bit capacity of [`BitSet256`] (variables, regions, dialogue nodes, enum sets, `<<once>>` choices).
pub const MAX_BITSET_BITS: usize = 256;

/// Stack-allocated, `Copy` 256-bit set whose word operations delegate directly to `jaquay_kernel::v1`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct BitSet256(pub [u64; 4]);

impl BitSet256 {
    pub const EMPTY: Self = Self([0; 4]);
    pub const ALL: Self = Self([u64::MAX; 4]);

    #[inline]
    pub const fn empty() -> Self {
        Self::EMPTY
    }

    #[inline]
    pub const fn from_u64(low: u64) -> Self {
        Self([low, 0, 0, 0])
    }

    #[inline]
    pub const fn low_u64(self) -> u64 {
        self.0[0]
    }

    #[inline]
    pub const fn words(self) -> [u64; 4] {
        self.0
    }

    #[inline]
    pub const fn from_words(words: [u64; 4]) -> Self {
        Self(words)
    }

    #[inline]
    pub fn singleton(idx: u32) -> Self {
        Self::EMPTY.insert(idx)
    }

    #[inline]
    pub fn full_up_to(n: usize) -> Self {
        let mut words = [0u64; 4];
        let clamped = n.min(MAX_BITSET_BITS);
        let full_words = clamped / 64;
        let rem = clamped % 64;
        for w in words.iter_mut().take(full_words) {
            *w = u64::MAX;
        }
        if full_words < 4 && rem > 0 {
            words[full_words] = (1u64 << rem) - 1;
        }
        Self(words)
    }

    #[inline]
    pub fn is_empty(self) -> bool {
        v1::bitset256_is_empty(self.0[0], self.0[1], self.0[2], self.0[3])
    }

    #[inline]
    pub fn contains(self, idx: u32) -> bool {
        v1::bitset256_contains(self.0[0], self.0[1], self.0[2], self.0[3], idx)
    }

    #[inline]
    pub fn insert(mut self, idx: u32) -> Self {
        let word = (idx / 64) as usize;
        if word < 4 {
            self.0[word] = v1::bitset_insert(self.0[word], idx % 64);
        }
        self
    }

    #[inline]
    pub fn set(&mut self, idx: u32) {
        *self = self.insert(idx);
    }

    #[inline]
    pub fn remove(mut self, idx: u32) -> Self {
        let word = (idx / 64) as usize;
        if word < 4 {
            self.0[word] = v1::bitset_remove(self.0[word], idx % 64);
        }
        self
    }

    #[inline]
    pub fn clear(&mut self, idx: u32) {
        *self = self.remove(idx);
    }

    #[inline]
    pub fn union(self, other: Self) -> Self {
        Self([
            v1::bitset_union(self.0[0], other.0[0]),
            v1::bitset_union(self.0[1], other.0[1]),
            v1::bitset_union(self.0[2], other.0[2]),
            v1::bitset_union(self.0[3], other.0[3]),
        ])
    }

    #[inline]
    pub fn intersect(self, other: Self) -> Self {
        Self([
            v1::bitset_intersect(self.0[0], other.0[0]),
            v1::bitset_intersect(self.0[1], other.0[1]),
            v1::bitset_intersect(self.0[2], other.0[2]),
            v1::bitset_intersect(self.0[3], other.0[3]),
        ])
    }

    #[inline]
    pub fn diff(self, other: Self) -> Self {
        Self([
            v1::bitset_diff(self.0[0], other.0[0]),
            v1::bitset_diff(self.0[1], other.0[1]),
            v1::bitset_diff(self.0[2], other.0[2]),
            v1::bitset_diff(self.0[3], other.0[3]),
        ])
    }

    #[inline]
    pub fn is_subset_of(self, other: Self) -> bool {
        v1::bitset256_subset(
            self.0[0], self.0[1], self.0[2], self.0[3], other.0[0], other.0[1], other.0[2],
            other.0[3],
        )
    }

    #[inline]
    pub fn intersects(self, other: Self) -> bool {
        v1::bitset256_intersects(
            self.0[0], self.0[1], self.0[2], self.0[3], other.0[0], other.0[1], other.0[2],
            other.0[3],
        )
    }

    #[inline]
    pub fn frame_preserved(pre: Self, post: Self, allowed: Self) -> bool {
        v1::bitset256_frame_preserved(
            pre.0[0], pre.0[1], pre.0[2], pre.0[3], post.0[0], post.0[1], post.0[2], post.0[3],
            allowed.0[0], allowed.0[1], allowed.0[2], allowed.0[3],
        )
    }

    #[inline]
    pub fn apply_masked_update(pre: Self, next: Self, allowed: Self) -> Self {
        Self([
            v1::apply_masked_update(pre.0[0], next.0[0], allowed.0[0]),
            v1::apply_masked_update(pre.0[1], next.0[1], allowed.0[1]),
            v1::apply_masked_update(pre.0[2], next.0[2], allowed.0[2]),
            v1::apply_masked_update(pre.0[3], next.0[3], allowed.0[3]),
        ])
    }

    #[inline]
    pub fn count_ones(self) -> u32 {
        self.0[0].count_ones()
            + self.0[1].count_ones()
            + self.0[2].count_ones()
            + self.0[3].count_ones()
    }

    #[inline]
    pub fn iter_ones(self) -> BitSet256Iter {
        BitSet256Iter {
            words: self.0,
            word_idx: 0,
        }
    }
}

impl BitOr for BitSet256 {
    type Output = Self;
    #[inline]
    fn bitor(self, rhs: Self) -> Self {
        self.union(rhs)
    }
}

impl BitOrAssign for BitSet256 {
    #[inline]
    fn bitor_assign(&mut self, rhs: Self) {
        *self = self.union(rhs);
    }
}

impl BitAnd for BitSet256 {
    type Output = Self;
    #[inline]
    fn bitand(self, rhs: Self) -> Self {
        self.intersect(rhs)
    }
}

impl BitAndAssign for BitSet256 {
    #[inline]
    fn bitand_assign(&mut self, rhs: Self) {
        *self = self.intersect(rhs);
    }
}

impl Not for BitSet256 {
    type Output = Self;
    #[inline]
    fn not(self) -> Self {
        Self([!self.0[0], !self.0[1], !self.0[2], !self.0[3]])
    }
}

impl std::fmt::LowerHex for BitSet256 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.0[1] == 0 && self.0[2] == 0 && self.0[3] == 0 {
            if f.alternate() {
                write!(f, "{:#x}", self.0[0])
            } else {
                write!(f, "{:x}", self.0[0])
            }
        } else {
            let prefix = if f.alternate() { "0x" } else { "" };
            write!(
                f,
                "{prefix}{:016x}_{:016x}_{:016x}_{:016x}",
                self.0[3], self.0[2], self.0[1], self.0[0]
            )
        }
    }
}

/// Ascending iterator over set bit indices (`0..256`) of a [`BitSet256`].
#[derive(Debug, Clone)]
pub struct BitSet256Iter {
    words: [u64; 4],
    word_idx: usize,
}

impl Iterator for BitSet256Iter {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        while self.word_idx < 4 {
            let w = self.words[self.word_idx];
            if w != 0 {
                let tz = w.trailing_zeros();
                self.words[self.word_idx] = w & (w - 1);
                return Some((self.word_idx as u32) * 64 + tz);
            }
            self.word_idx += 1;
        }
        None
    }
}
