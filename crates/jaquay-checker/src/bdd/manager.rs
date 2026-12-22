//! Reduced Ordered Binary Decision Diagram (ROBBD) manager with unique table and operation caches.

use super::{Bdd, FALSE, SymbolicError, TRUE};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, Copy)]
pub(super) struct BddNode {
    var: u32,
    low: Bdd,
    high: Bdd,
}

/// Canonical Reduced Ordered Binary Decision Diagram manager with fused relational product
/// (`and_exists`) and order-preserving masked variable renaming.
pub struct BddManager {
    nodes: Vec<BddNode>,
    unique: HashMap<(u32, Bdd, Bdd), Bdd>,
    not_cache: HashMap<Bdd, Bdd>,
    ite_cache: HashMap<(Bdd, Bdd, Bdd), Bdd>,
    exists_cache: HashMap<(Bdd, usize), Bdd>,
    and_exists_cache: HashMap<(Bdd, Bdd, usize), Bdd>,
    /// Registered quantification cubes: `(var_set, max_var)`.
    cubes: Vec<(HashSet<u32>, u32)>,
    max_nodes: usize,
}

impl BddManager {
    pub fn new(max_nodes: usize) -> Self {
        let mut nodes = Vec::with_capacity(4096);
        // Reserve sentinel slots 0 (FALSE) and 1 (TRUE).
        nodes.push(BddNode {
            var: u32::MAX,
            low: FALSE,
            high: FALSE,
        });
        nodes.push(BddNode {
            var: u32::MAX,
            low: TRUE,
            high: TRUE,
        });
        Self {
            nodes,
            unique: HashMap::with_capacity(4096),
            not_cache: HashMap::with_capacity(1024),
            ite_cache: HashMap::with_capacity(4096),
            exists_cache: HashMap::with_capacity(1024),
            and_exists_cache: HashMap::with_capacity(2048),
            cubes: Vec::new(),
            max_nodes: max_nodes.max(64),
        }
    }

    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    #[inline]
    pub(super) fn node_var(&self, b: Bdd) -> u32 {
        self.nodes[b as usize].var
    }

    #[inline]
    pub(super) fn node_low(&self, b: Bdd) -> Bdd {
        self.nodes[b as usize].low
    }

    #[inline]
    pub(super) fn node_high(&self, b: Bdd) -> Bdd {
        self.nodes[b as usize].high
    }

    pub fn mk(&mut self, var: u32, low: Bdd, high: Bdd) -> Result<Bdd, SymbolicError> {
        if low == high {
            return Ok(low);
        }
        if let Some(&id) = self.unique.get(&(var, low, high)) {
            return Ok(id);
        }
        if self.nodes.len() >= self.max_nodes {
            return Err(SymbolicError::NodeLimitExceeded {
                limit: self.max_nodes,
            });
        }
        let id = self.nodes.len() as Bdd;
        self.nodes.push(BddNode { var, low, high });
        self.unique.insert((var, low, high), id);
        Ok(id)
    }

    pub fn var(&mut self, v: u32) -> Result<Bdd, SymbolicError> {
        self.mk(v, FALSE, TRUE)
    }

    pub fn nvar(&mut self, v: u32) -> Result<Bdd, SymbolicError> {
        self.mk(v, TRUE, FALSE)
    }

    pub fn not(&mut self, a: Bdd) -> Result<Bdd, SymbolicError> {
        if a == FALSE {
            return Ok(TRUE);
        }
        if a == TRUE {
            return Ok(FALSE);
        }
        if let Some(&res) = self.not_cache.get(&a) {
            return Ok(res);
        }
        let v = self.node_var(a);
        let lo = self.not(self.node_low(a))?;
        let hi = self.not(self.node_high(a))?;
        let res = self.mk(v, lo, hi)?;
        self.not_cache.insert(a, res);
        Ok(res)
    }

    pub fn ite(&mut self, f: Bdd, g: Bdd, h: Bdd) -> Result<Bdd, SymbolicError> {
        if f == TRUE {
            return Ok(g);
        }
        if f == FALSE {
            return Ok(h);
        }
        if g == h {
            return Ok(g);
        }
        if g == TRUE && h == FALSE {
            return Ok(f);
        }
        if g == FALSE && h == TRUE {
            return self.not(f);
        }
        if let Some(&res) = self.ite_cache.get(&(f, g, h)) {
            return Ok(res);
        }
        let vf = self.node_var(f);
        let vg = self.node_var(g);
        let vh = self.node_var(h);
        let top = vf.min(vg).min(vh);

        let (f_lo, f_hi) = if vf == top {
            (self.node_low(f), self.node_high(f))
        } else {
            (f, f)
        };
        let (g_lo, g_hi) = if vg == top {
            (self.node_low(g), self.node_high(g))
        } else {
            (g, g)
        };
        let (h_lo, h_hi) = if vh == top {
            (self.node_low(h), self.node_high(h))
        } else {
            (h, h)
        };

        let lo = self.ite(f_lo, g_lo, h_lo)?;
        let hi = self.ite(f_hi, g_hi, h_hi)?;
        let res = self.mk(top, lo, hi)?;
        self.ite_cache.insert((f, g, h), res);
        Ok(res)
    }

    pub fn and(&mut self, a: Bdd, b: Bdd) -> Result<Bdd, SymbolicError> {
        if a == FALSE || b == FALSE {
            return Ok(FALSE);
        }
        if a == TRUE {
            return Ok(b);
        }
        if b == TRUE || a == b {
            return Ok(a);
        }
        let (x, y) = if a < b { (a, b) } else { (b, a) };
        self.ite(x, y, FALSE)
    }

    pub fn or(&mut self, a: Bdd, b: Bdd) -> Result<Bdd, SymbolicError> {
        if a == TRUE || b == TRUE {
            return Ok(TRUE);
        }
        if a == FALSE {
            return Ok(b);
        }
        if b == FALSE || a == b {
            return Ok(a);
        }
        let (x, y) = if a < b { (a, b) } else { (b, a) };
        self.ite(x, TRUE, y)
    }

    pub fn xor(&mut self, a: Bdd, b: Bdd) -> Result<Bdd, SymbolicError> {
        if a == FALSE {
            return Ok(b);
        }
        if b == FALSE {
            return Ok(a);
        }
        if a == TRUE {
            return self.not(b);
        }
        if b == TRUE {
            return self.not(a);
        }
        if a == b {
            return Ok(FALSE);
        }
        let (x, y) = if a < b { (a, b) } else { (b, a) };
        let ny = self.not(y)?;
        self.ite(x, ny, y)
    }

    pub fn iff(&mut self, a: Bdd, b: Bdd) -> Result<Bdd, SymbolicError> {
        if a == b {
            return Ok(TRUE);
        }
        if a == TRUE {
            return Ok(b);
        }
        if b == TRUE {
            return Ok(a);
        }
        if a == FALSE {
            return self.not(b);
        }
        if b == FALSE {
            return self.not(a);
        }
        let (x, y) = if a < b { (a, b) } else { (b, a) };
        let ny = self.not(y)?;
        self.ite(x, y, ny)
    }

    pub fn implies(&mut self, a: Bdd, b: Bdd) -> Result<Bdd, SymbolicError> {
        if a == FALSE || b == TRUE || a == b {
            return Ok(TRUE);
        }
        if a == TRUE {
            return Ok(b);
        }
        if b == FALSE {
            return self.not(a);
        }
        self.ite(a, b, TRUE)
    }

    /// Registers a set of BDD variable indices as a reusable existential-quantification cube.
    pub fn register_cube(&mut self, vars: &[u32]) -> usize {
        let mut set = HashSet::with_capacity(vars.len());
        let mut max_v = 0u32;
        for &v in vars {
            set.insert(v);
            if v > max_v {
                max_v = v;
            }
        }
        let id = self.cubes.len();
        self.cubes.push((set, max_v));
        id
    }

    pub fn exists(&mut self, f: Bdd, cube_id: usize) -> Result<Bdd, SymbolicError> {
        if f <= TRUE || self.cubes[cube_id].0.is_empty() {
            return Ok(f);
        }
        let vf = self.node_var(f);
        if vf > self.cubes[cube_id].1 {
            return Ok(f);
        }
        if let Some(&res) = self.exists_cache.get(&(f, cube_id)) {
            return Ok(res);
        }
        let lo = self.exists(self.node_low(f), cube_id)?;
        let res = if self.cubes[cube_id].0.contains(&vf) {
            if lo == TRUE {
                TRUE
            } else {
                let hi = self.exists(self.node_high(f), cube_id)?;
                self.or(lo, hi)?
            }
        } else {
            let hi = self.exists(self.node_high(f), cube_id)?;
            self.mk(vf, lo, hi)?
        };
        self.exists_cache.insert((f, cube_id), res);
        Ok(res)
    }

    /// Fused relational product: computes `exists(cube, a & b)` in a single memoized pass.
    pub fn and_exists(&mut self, a: Bdd, b: Bdd, cube_id: usize) -> Result<Bdd, SymbolicError> {
        if a == FALSE || b == FALSE {
            return Ok(FALSE);
        }
        if a == TRUE {
            return self.exists(b, cube_id);
        }
        if b == TRUE || a == b {
            return self.exists(a, cube_id);
        }
        if self.cubes[cube_id].0.is_empty() {
            return self.and(a, b);
        }
        let va = self.node_var(a);
        let vb = self.node_var(b);
        let top = va.min(vb);
        if top > self.cubes[cube_id].1 {
            return self.and(a, b);
        }
        let key = if a < b { (a, b, cube_id) } else { (b, a, cube_id) };
        if let Some(&res) = self.and_exists_cache.get(&key) {
            return Ok(res);
        }
        let (a_lo, a_hi) = if va == top {
            (self.node_low(a), self.node_high(a))
        } else {
            (a, a)
        };
        let (b_lo, b_hi) = if vb == top {
            (self.node_low(b), self.node_high(b))
        } else {
            (b, b)
        };

        let res = if self.cubes[cube_id].0.contains(&top) {
            let lo = self.and_exists(a_lo, b_lo, cube_id)?;
            if lo == TRUE {
                TRUE
            } else {
                let hi = self.and_exists(a_hi, b_hi, cube_id)?;
                self.or(lo, hi)?
            }
        } else {
            let lo = self.and_exists(a_lo, b_lo, cube_id)?;
            let hi = self.and_exists(a_hi, b_hi, cube_id)?;
            self.mk(top, lo, hi)?
        };
        self.and_exists_cache.insert(key, res);
        Ok(res)
    }

    /// Order-preserving linear pass renaming every odd variable `2*b + 1` in `f` to `2*b`.
    /// Precondition: for every odd variable `2*b + 1` present in `f`, `2*b` is NOT in `f`.
    pub fn rename_next_to_curr(&mut self, f: Bdd) -> Result<Bdd, SymbolicError> {
        let mut memo = HashMap::new();
        self.rename_next_to_curr_rec(f, &mut memo)
    }

    pub(super) fn rename_next_to_curr_rec(
        &mut self,
        f: Bdd,
        memo: &mut HashMap<Bdd, Bdd>,
    ) -> Result<Bdd, SymbolicError> {
        if f <= TRUE {
            return Ok(f);
        }
        if let Some(&res) = memo.get(&f) {
            return Ok(res);
        }
        let v = self.node_var(f);
        let new_v = if v & 1 == 1 { v - 1 } else { v };
        let lo = self.rename_next_to_curr_rec(self.node_low(f), memo)?;
        let hi = self.rename_next_to_curr_rec(self.node_high(f), memo)?;
        let res = self.mk(new_v, lo, hi)?;
        memo.insert(f, res);
        Ok(res)
    }

    /// Order-preserving linear pass renaming even variables `2*b` with `b in mask` to `2*b + 1`.
    /// Precondition: `f` contains only even (`curr`) variables.
    pub fn rename_curr_to_next_masked(
        &mut self,
        f: Bdd,
        mod_bits: &HashSet<u32>,
    ) -> Result<Bdd, SymbolicError> {
        if f <= TRUE || mod_bits.is_empty() {
            return Ok(f);
        }
        let mut memo = HashMap::new();
        self.rename_curr_to_next_masked_rec(f, mod_bits, &mut memo)
    }

    pub(super) fn rename_curr_to_next_masked_rec(
        &mut self,
        f: Bdd,
        mod_bits: &HashSet<u32>,
        memo: &mut HashMap<Bdd, Bdd>,
    ) -> Result<Bdd, SymbolicError> {
        if f <= TRUE {
            return Ok(f);
        }
        if let Some(&res) = memo.get(&f) {
            return Ok(res);
        }
        let v = self.node_var(f);
        let new_v = if (v & 1 == 0) && mod_bits.contains(&(v / 2)) {
            v + 1
        } else {
            v
        };
        let lo = self.rename_curr_to_next_masked_rec(self.node_low(f), mod_bits, memo)?;
        let hi = self.rename_curr_to_next_masked_rec(self.node_high(f), mod_bits, memo)?;
        let res = self.mk(new_v, lo, hi)?;
        memo.insert(f, res);
        Ok(res)
    }

    /// Extracts one satisfying assignment `(var, val)` for `f`, preferring `false` branches
    /// whenever satisfiable so omitted bits safely default to `false` (`0`).
    pub fn sat_one(&self, f: Bdd) -> Option<Vec<(u32, bool)>> {
        if f == FALSE {
            return None;
        }
        let mut out = Vec::new();
        let mut cur = f;
        while cur > TRUE {
            let v = self.node_var(cur);
            let lo = self.node_low(cur);
            let hi = self.node_high(cur);
            if lo != FALSE {
                out.push((v, false));
                cur = lo;
            } else {
                out.push((v, true));
                cur = hi;
            }
        }
        Some(out)
    }

    /// Counts satisfying assignments of a state-set BDD `f` defined over even `curr` variables
    /// `{0, 2, ..., 2*(num_state_bits - 1)}`.
    pub fn sat_count_curr(&self, f: Bdd, num_state_bits: usize) -> (f64, Option<u128>) {
        if f == FALSE {
            return (0.0, Some(0));
        }
        if f == TRUE {
            let approx = 2.0f64.powi(num_state_bits as i32);
            let exact = if num_state_bits < 128 {
                Some(1u128 << num_state_bits)
            } else {
                None
            };
            return (approx, exact);
        }
        let mut memo_f64: HashMap<Bdd, f64> = HashMap::new();
        let mut memo_u128: HashMap<Bdd, Option<u128>> = HashMap::new();
        let root_idx = (self.node_var(f) / 2) as usize;
        let sub_f64 = self.count_f64(f, num_state_bits, &mut memo_f64);
        let approx = sub_f64 * 2.0f64.powi(root_idx as i32);

        let sub_u128 = self.count_u128(f, num_state_bits, &mut memo_u128);
        let exact = sub_u128.and_then(|v| {
            if root_idx < 128 {
                v.checked_shl(root_idx as u32)
            } else {
                None
            }
        });
        (approx, exact)
    }

    pub(super) fn count_f64(&self, u: Bdd, total: usize, memo: &mut HashMap<Bdd, f64>) -> f64 {
        if let Some(&v) = memo.get(&u) {
            return v;
        }
        let idx = (self.node_var(u) / 2) as usize;
        let contrib = |child: Bdd, m: &mut HashMap<Bdd, f64>| -> f64 {
            if child == FALSE {
                0.0
            } else if child == TRUE {
                2.0f64.powi((total - 1 - idx) as i32)
            } else {
                let c_idx = (self.node_var(child) / 2) as usize;
                self.count_f64(child, total, m) * 2.0f64.powi((c_idx - idx - 1) as i32)
            }
        };
        let lo = contrib(self.node_low(u), memo);
        let hi = contrib(self.node_high(u), memo);
        let sum = lo + hi;
        memo.insert(u, sum);
        sum
    }

    pub(super) fn count_u128(&self, u: Bdd, total: usize, memo: &mut HashMap<Bdd, Option<u128>>) -> Option<u128> {
        if let Some(&v) = memo.get(&u) {
            return v;
        }
        let idx = (self.node_var(u) / 2) as usize;
        let contrib = |child: Bdd, m: &mut HashMap<Bdd, Option<u128>>| -> Option<u128> {
            if child == FALSE {
                Some(0)
            } else if child == TRUE {
                let shift = total - 1 - idx;
                if shift < 128 { Some(1u128 << shift) } else { None }
            } else {
                let c_idx = (self.node_var(child) / 2) as usize;
                let shift = c_idx - idx - 1;
                let sub = self.count_u128(child, total, m)?;
                if shift < 128 {
                    sub.checked_shl(shift as u32)
                } else {
                    None
                }
            }
        };
        let lo = contrib(self.node_low(u), memo);
        let hi = contrib(self.node_high(u), memo);
        let sum = match (lo, hi) {
            (Some(a), Some(b)) => a.checked_add(b),
            _ => None,
        };
        memo.insert(u, sum);
        sum
    }
}
