import JaquayMetatheory.BitBlast

namespace JaquayMetatheory.Kernel

open JaquayMetatheory.BitBlast

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-!
# JaquayScript Kernel Formal Model (Lean 4)

Mirrors `crates/jaquay-kernel/src/v1.rs` bit-for-bit over `BitVec 64` and `Int`,
proving:
- Frame Preservation Law (Hard-Core Invariant I3)
- BitSet64 algebraic laws
- Bounded clamping invariants (Hard-Core Invariant I2)
- Exact signed 64-bit overflow guards and saturating arithmetic (Hard-Core Invariant I2)
- Packed 4-slot detour stack push/pop exact round-trip and depth accounting (Hard-Core Invariant I4)
- 64-region NavMap BFS frontier iteration: monotonicity, reflexivity, soundness, completeness

All bit-vector facts are proved with the kernel-checked `bits` tactic from
`JaquayMetatheory.BitBlast` (no `bv_decide` / `native_decide` native-code axioms).
-/

abbrev Mask64 := BitVec 64

def framePreserved (pre post allowedMask : Mask64) : Bool :=
  ((pre ^^^ post) &&& (~~~allowedMask)) == 0#64

def applyMaskedUpdate (pre next allowedMask : Mask64) : Mask64 :=
  (pre &&& (~~~allowedMask)) ||| (next &&& allowedMask)

def bitsetSubset (a b : Mask64) : Bool :=
  (a &&& (~~~b)) == 0#64

def bitsetUnion (a b : Mask64) : Mask64 := a ||| b
def bitsetIntersect (a b : Mask64) : Mask64 := a &&& b
def bitsetDiff (a b : Mask64) : Mask64 := a &&& (~~~b)

theorem framePreserved_refl (s mask : Mask64) :
    framePreserved s s mask = true := by
  unfold framePreserved
  rw [beq_iff_eq]
  bits []

theorem framePreserved_applyMasked (pre next mask : Mask64) :
    framePreserved pre (applyMaskedUpdate pre next mask) mask = true := by
  unfold framePreserved applyMaskedUpdate
  rw [beq_iff_eq]
  bits []

theorem applyMasked_outside_eq (pre next mask : Mask64) :
    (applyMaskedUpdate pre next mask) &&& (~~~mask) = pre &&& (~~~mask) := by
  unfold applyMaskedUpdate
  bits []

theorem applyMasked_inside_eq (pre next mask : Mask64) :
    (applyMaskedUpdate pre next mask) &&& mask = next &&& mask := by
  unfold applyMaskedUpdate
  bits []

theorem bitsetSubset_refl (a : Mask64) :
    bitsetSubset a a = true := by
  unfold bitsetSubset
  rw [beq_iff_eq]
  bits []

theorem bitsetSubset_union_left (a b : Mask64) :
    bitsetSubset a (bitsetUnion a b) = true := by
  unfold bitsetSubset bitsetUnion
  rw [beq_iff_eq]
  bits []

theorem bitsetSubset_union_right (a b : Mask64) :
    bitsetSubset b (bitsetUnion a b) = true := by
  unfold bitsetSubset bitsetUnion
  rw [beq_iff_eq]
  bits []

/-- Bitwise characterisation of `bitsetSubset`. -/
theorem bitsetSubset_iff (a b : Mask64) :
    bitsetSubset a b = true ↔ ∀ i, a.getLsbD i = true → b.getLsbD i = true := by
  unfold bitsetSubset
  rw [beq_iff_eq]
  constructor
  · intro h i hi
    have := congrArg (fun x => BitVec.getLsbD x i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      Bool.true_and] at this
    have hlt : i < 64 := BitVec.lt_of_getLsbD hi
    simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_false'] at this
    exact this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    cases ha : a.getLsbD i
    · rfl
    · simp [h i ha]

theorem bitsetSubset_trans (a b c : Mask64)
    (hab : bitsetSubset a b = true)
    (hbc : bitsetSubset b c = true) :
    bitsetSubset a c = true := by
  rw [bitsetSubset_iff] at *
  exact fun i hi => hbc i (hab i hi)

theorem nav_frontier_monotonic (visited neighbors : Mask64) :
    bitsetSubset visited (bitsetUnion visited neighbors) = true :=
  bitsetSubset_union_left visited neighbors

/-! ## Bounded Clamping (Hard-Core Invariant I2) -/

def clampInt (v lo hi : Int) : Int :=
  if lo > hi then lo
  else if v < lo then lo
  else if v > hi then hi
  else v

theorem clampInt_in_bounds (v lo hi : Int) (h : lo ≤ hi) :
    lo ≤ clampInt v lo hi ∧ clampInt v lo hi ≤ hi := by
  unfold clampInt
  omega

theorem clampInt_idempotent (v lo hi : Int) (h : lo ≤ hi) :
    clampInt (clampInt v lo hi) lo hi = clampInt v lo hi := by
  unfold clampInt
  omega

/-! ## Packed 4-Slot Bounded Detour Stack (Hard-Core Invariant I4) -/

def retAddrMask : Mask64 := 0x7FFF#64

def detourDepth (stack : Mask64) : Mask64 :=
  stack &&& 0xF#64

def detourPush (stack retAddr : Mask64) : Mask64 :=
  let d := stack &&& 0xF#64
  let p := retAddr &&& retAddrMask
  if d == 0#64 then
    (stack &&& (~~~(retAddrMask <<< 4)) &&& (~~~0xF#64)) ||| (p <<< 4) ||| 1#64
  else if d == 1#64 then
    (stack &&& (~~~(retAddrMask <<< 19)) &&& (~~~0xF#64)) ||| (p <<< 19) ||| 2#64
  else if d == 2#64 then
    (stack &&& (~~~(retAddrMask <<< 34)) &&& (~~~0xF#64)) ||| (p <<< 34) ||| 3#64
  else if d == 3#64 then
    (stack &&& (~~~(retAddrMask <<< 49)) &&& (~~~0xF#64)) ||| (p <<< 49) ||| 4#64
  else
    stack

def detourTop (stack : Mask64) : Mask64 :=
  let d := stack &&& 0xF#64
  if d == 1#64 then (stack >>> 4) &&& retAddrMask
  else if d == 2#64 then (stack >>> 19) &&& retAddrMask
  else if d == 3#64 then (stack >>> 34) &&& retAddrMask
  else if d == 4#64 then (stack >>> 49) &&& retAddrMask
  else 0#64

def detourPop (stack : Mask64) : Mask64 :=
  let d := stack &&& 0xF#64
  if d == 1#64 then (stack &&& (~~~(retAddrMask <<< 4)) &&& (~~~0xF#64)) ||| 0#64
  else if d == 2#64 then (stack &&& (~~~(retAddrMask <<< 19)) &&& (~~~0xF#64)) ||| 1#64
  else if d == 3#64 then (stack &&& (~~~(retAddrMask <<< 34)) &&& (~~~0xF#64)) ||| 2#64
  else if d == 4#64 then (stack &&& (~~~(retAddrMask <<< 49)) &&& (~~~0xF#64)) ||| 3#64
  else stack

/-- Canonical stack invariant: all unused slots above `depth` are zeroed, and `depth ≤ 4`. -/
def canonicalStack (stack : Mask64) : Bool :=
  let d := stack &&& 0xF#64
  (d == 0#64 && (stack >>> 4) == 0#64) ||
  (d == 1#64 && (stack >>> 19) == 0#64) ||
  (d == 2#64 && (stack >>> 34) == 0#64) ||
  (d == 3#64 && (stack >>> 49) == 0#64) ||
  (d == 4#64)

/-! ### Nibble-level lemmas (kernel-checked case analysis on the depth nibble) -/

theorem nib_cases16 (s : Mask64) : ∃ c, s.toNat % 16 = c ∧ c < 16 :=
  ⟨_, rfl, Nat.mod_lt _ (by decide)⟩

theorem canonical_nib_le4 (s : Mask64) (h : canonicalStack s = true) : s.toNat % 16 ≤ 4 := by
  obtain ⟨c, hc, hc16⟩ := nib_cases16 s
  unfold canonicalStack at h
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨
      c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | omega | (nibsimp [hc] at h)

theorem push_nib (s a : Mask64) (c : Nat) (hc : s.toNat % 16 = c) (hc4 : c < 4) :
    (detourPush s a).toNat % 16 = c + 1 := by
  unfold detourPush retAddrMask
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
  nibsimp [hc] <;>
  apply nib_of_eq _ _ (by decide) <;>
  bits []

theorem pop_nib (s : Mask64) (c : Nat) (hc : s.toNat % 16 = c) (h1 : 1 ≤ c) (h4 : c ≤ 4) :
    (detourPop s).toNat % 16 = c - 1 := by
  unfold detourPop retAddrMask
  rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl <;>
  nibsimp [hc] <;>
  apply nib_of_eq _ _ (by decide) <;>
  bits []

theorem push_noop_of_ge4 (s a : Mask64) (h : 4 ≤ s.toNat % 16) : detourPush s a = s := by
  obtain ⟨c, hc, hc16⟩ := nib_cases16 s
  unfold detourPush
  rcases (by omega : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨
      c = 13 ∨ c = 14 ∨ c = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  nibsimp [hc]

theorem pop_noop (s : Mask64) (h : s.toNat % 16 = 0 ∨ 5 ≤ s.toNat % 16) : detourPop s = s := by
  obtain ⟨c, hc, hc16⟩ := nib_cases16 s
  unfold detourPop
  rcases (by omega : c = 0 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨
      c = 13 ∨ c = 14 ∨ c = 15) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  nibsimp [hc]

/-! ### Detour stack laws -/

theorem detour_top_after_push (stack retAddr : Mask64)
    (hCan : (stack &&& 0xF#64) < 4#64) :
    detourTop (detourPush stack retAddr) = (retAddr &&& retAddrMask) := by
  have hlt : stack.toNat % 16 < 4 := (nib_lt_iff stack 4 (by decide)).mp hCan
  obtain ⟨c, hc, hc4⟩ : ∃ c, stack.toNat % 16 = c ∧ c < 4 := ⟨_, rfl, hlt⟩
  have hpn := push_nib stack retAddr c hc hc4
  unfold detourTop
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
  nibsimp [hpn] <;>
  unfold detourPush retAddrMask <;>
  nibsimp [hc] <;>
  bits []

theorem detour_pop_after_push (stack retAddr : Mask64)
    (hCanon : canonicalStack stack = true)
    (hCan : (stack &&& 0xF#64) < 4#64) :
    detourPop (detourPush stack retAddr) = stack := by
  have hlt : stack.toNat % 16 < 4 := (nib_lt_iff stack 4 (by decide)).mp hCan
  obtain ⟨c, hc, hc4⟩ : ∃ c, stack.toNat % 16 = c ∧ c < 4 := ⟨_, rfl, hlt⟩
  have hpn := push_nib stack retAddr c hc hc4
  unfold detourPop
  unfold canonicalStack at hCanon
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
  nibsimp [hc, hpn] at hCanon ⊢ <;>
  unfold detourPush retAddrMask <;>
  nibsimp [hc] <;>
  bits [nib_bit stack, hc, ushr_zero_bit stack _ hCanon]

theorem detour_push_preserves_canonical (stack retAddr : Mask64)
    (hCanon : canonicalStack stack = true) :
    canonicalStack (detourPush stack retAddr) = true := by
  have hle := canonical_nib_le4 stack hCanon
  by_cases h4 : stack.toNat % 16 = 4
  · rw [push_noop_of_ge4 stack retAddr (by omega)]
    exact hCanon
  · obtain ⟨c, hc, hc4⟩ : ∃ c, stack.toNat % 16 = c ∧ c < 4 := ⟨_, rfl, by omega⟩
    have hpn := push_nib stack retAddr c hc hc4
    unfold canonicalStack
    unfold canonicalStack at hCanon
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    nibsimp [hc, hpn] at hCanon ⊢ <;>
    unfold detourPush retAddrMask <;>
    nibsimp [hc] <;>
    bits [nib_bit stack, hc, ushr_zero_bit stack _ hCanon]

theorem detour_pop_preserves_canonical (stack : Mask64)
    (hCanon : canonicalStack stack = true) :
    canonicalStack (detourPop stack) = true := by
  have hle := canonical_nib_le4 stack hCanon
  by_cases h0 : stack.toNat % 16 = 0
  · rw [pop_noop stack (Or.inl h0)]
    exact hCanon
  · obtain ⟨c, hc, hc1, hc4⟩ : ∃ c, stack.toNat % 16 = c ∧ 1 ≤ c ∧ c ≤ 4 :=
      ⟨_, rfl, by omega, hle⟩
    have hpn := pop_nib stack c hc hc1 hc4
    unfold canonicalStack
    unfold canonicalStack at hCanon
    rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4) with rfl | rfl | rfl | rfl <;>
    nibsimp [hc, hpn] at hCanon ⊢ <;>
    unfold detourPop retAddrMask <;>
    nibsimp [hc] <;>
    first
    | bits [nib_bit stack, hc, ushr_zero_bit stack _ hCanon]
    | bits [nib_bit stack, hc]

/-! ## Detour stack depth accounting (Hard-Core Invariant I4) -/

/-- `detour_push_packed` on a non-full stack increments the depth nibble by exactly one. -/
theorem detourDepth_push (s a : Mask64) (h : detourDepth s < 4#64) :
    detourDepth (detourPush s a) = detourDepth s + 1#64 := by
  unfold detourDepth at *
  have hlt : s.toNat % 16 < 4 := (nib_lt_iff s 4 (by decide)).mp h
  have hpn := push_nib s a _ rfl hlt
  apply BitVec.eq_of_toNat_eq
  rw [nib_toNat, hpn, BitVec.toNat_add, nib_toNat, BitVec.toNat_ofNat]
  omega

/-- Same statement over natural numbers (`depth(push s a) = depth s + 1`). -/
theorem detourDepth_push_toNat (s a : Mask64) (h : detourDepth s < 4#64) :
    (detourDepth (detourPush s a)).toNat = (detourDepth s).toNat + 1 := by
  unfold detourDepth at *
  have hlt : s.toNat % 16 < 4 := (nib_lt_iff s 4 (by decide)).mp h
  rw [nib_toNat, nib_toNat, push_nib s a _ rfl hlt]

/-- `detour_pop_packed` on a non-empty stack (`0 < depth ≤ 4`) decrements the depth by exactly one. -/
theorem detourDepth_pop (s : Mask64) (h0 : 0#64 < detourDepth s) (h4 : detourDepth s ≤ 4#64) :
    detourDepth (detourPop s) = detourDepth s - 1#64 := by
  unfold detourDepth at *
  have hpos : 0 < s.toNat % 16 := (lt_nib_iff s 0 (by decide)).mp h0
  have hle : s.toNat % 16 ≤ 4 := (nib_le_iff s 4 (by decide)).mp h4
  have hpn := pop_nib s _ rfl hpos hle
  apply BitVec.eq_of_toNat_eq
  rw [nib_toNat, hpn, BitVec.toNat_sub, nib_toNat, BitVec.toNat_ofNat]
  omega

/-- Same statement over natural numbers (`depth(pop s) = depth s - 1`). -/
theorem detourDepth_pop_toNat (s : Mask64) (h0 : 0#64 < detourDepth s) (h4 : detourDepth s ≤ 4#64) :
    (detourDepth (detourPop s)).toNat = (detourDepth s).toNat - 1 := by
  unfold detourDepth at *
  have hpos : 0 < s.toNat % 16 := (lt_nib_iff s 0 (by decide)).mp h0
  have hle : s.toNat % 16 ≤ 4 := (nib_le_iff s 4 (by decide)).mp h4
  rw [nib_toNat, nib_toNat, pop_nib s _ rfl hpos hle]

/-- A full stack (`depth == 4`) is left bit-for-bit unchanged by `push` (bounded recursion, no overwrite). -/
theorem detourPush_full_noop (s a : Mask64) (h : detourDepth s = 4#64) :
    detourPush s a = s := by
  unfold detourDepth at h
  have := (nib_eq_iff s 4 (by decide)).mp h
  exact push_noop_of_ge4 s a (by omega)

/-- More generally, any non-canonical depth `≥ 4` is a `push` no-op. -/
theorem detourPush_overfull_noop (s a : Mask64) (h : 4#64 ≤ detourDepth s) :
    detourPush s a = s := by
  unfold detourDepth at h
  exact push_noop_of_ge4 s a ((le_nib_iff s 4 (by decide)).mp h)

/-- Popping an empty stack is a no-op. -/
theorem detourPop_empty_noop (s : Mask64) (h : detourDepth s = 0#64) :
    detourPop s = s := by
  unfold detourDepth at h
  exact pop_noop s (Or.inl ((nib_eq_iff s 0 (by decide)).mp h))

/-- Canonical stacks have depth at most `MAX_DETOUR_DEPTH = 4`. -/
theorem detourDepth_le_four_of_canonical (s : Mask64) (h : canonicalStack s = true) :
    detourDepth s ≤ 4#64 := by
  unfold detourDepth
  exact (nib_le_iff s 4 (by decide)).mpr (canonical_nib_le4 s h)

/-! ## Signed 64-bit arithmetic guards (Hard-Core Invariant I2: no signed overflow UB)

The Rust kernel works on `i64`. We model it twice:

* over mathematical `Int` with the exact `i64` bounds `[-2^63, 2^63 - 1]`, and
* bit-for-bit over `BitVec 64` with signed comparisons (`BitVec.slt` / `BitVec.sle`),
  linked to Lean core's `BitVec.saddOverflow` / `BitVec.ssubOverflow` / `BitVec.sdivOverflow`.
-/

/-- `i64::MIN = -2^63`. -/
def i64Min : Int := -9223372036854775808
/-- `i64::MAX = 2^63 - 1`. -/
def i64Max : Int := 9223372036854775807

theorem i64Min_eq : i64Min = -(2 ^ 63) := by decide
theorem i64Max_eq : i64Max = 2 ^ 63 - 1 := by decide

/-- `x` is representable as a signed 64-bit integer. -/
def InI64 (x : Int) : Prop := i64Min ≤ x ∧ x ≤ i64Max

/-- Mirror of `checked_add_safe`. -/
def checkedAddSafe (a b : Int) : Bool :=
  if b > 0 then decide (a ≤ i64Max - b)
  else if b < 0 then decide (a ≥ i64Min - b)
  else true

/-- Mirror of `checked_sub_safe`. -/
def checkedSubSafe (a b : Int) : Bool :=
  if b > 0 then decide (a ≥ i64Min + b)
  else if b < 0 then decide (a ≤ i64Max + b)
  else true

/-- Mirror of `checked_div_safe` (`b != 0 && !(a == i64::MIN && b == -1)`). -/
def checkedDivSafe (a b : Int) : Bool :=
  b != 0 && !(a == i64Min && b == -1)

/-- The guard expressions `i64::MAX - b` / `i64::MIN - b` evaluated by `checked_add_safe`
themselves never overflow on the branch where they are computed. -/
theorem checkedAddSafe_guards_in_range (b : Int) (hb : InI64 b) :
    (b > 0 → InI64 (i64Max - b)) ∧ (b < 0 → InI64 (i64Min - b)) := by
  unfold InI64 i64Min i64Max at *
  omega

/-- The guard expressions `i64::MIN + b` / `i64::MAX + b` evaluated by `checked_sub_safe`
themselves never overflow on the branch where they are computed. -/
theorem checkedSubSafe_guards_in_range (b : Int) (hb : InI64 b) :
    (b > 0 → InI64 (i64Min + b)) ∧ (b < 0 → InI64 (i64Max + b)) := by
  unfold InI64 i64Min i64Max at *
  omega

/-- `checked_add_safe` characterizes EXACT signed 64-bit non-overflow of `a + b`. -/
theorem checkedAddSafe_iff (a b : Int) (ha : InI64 a) (hb : InI64 b) :
    checkedAddSafe a b = true ↔ InI64 (a + b) := by
  unfold checkedAddSafe InI64 i64Min i64Max at *
  by_cases h1 : b > 0
  · simp only [h1, ite_true, decide_eq_true_eq]; omega
  · by_cases h2 : b < 0
    · simp only [h1, h2, ite_true, ite_false, decide_eq_true_eq]; omega
    · simp only [h1, h2, ite_false, true_iff]; omega

/-- `checked_sub_safe` characterizes EXACT signed 64-bit non-overflow of `a - b`. -/
theorem checkedSubSafe_iff (a b : Int) (ha : InI64 a) (hb : InI64 b) :
    checkedSubSafe a b = true ↔ InI64 (a - b) := by
  unfold checkedSubSafe InI64 i64Min i64Max at *
  by_cases h1 : b > 0
  · simp only [h1, ite_true, decide_eq_true_eq]; omega
  · by_cases h2 : b < 0
    · simp only [h1, h2, ite_true, ite_false, decide_eq_true_eq]; omega
    · simp only [h1, h2, ite_false, true_iff]; omega

/-- `checked_div_safe` characterizes exactly when Rust's truncating `a / b` neither traps
(division by zero) nor overflows signed 64-bit arithmetic. -/
theorem checkedDivSafe_iff (a b : Int) (ha : InI64 a) (hb : InI64 b) :
    checkedDivSafe a b = true ↔ b ≠ 0 ∧ InI64 (a.tdiv b) := by
  unfold checkedDivSafe
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  have hN : (a.tdiv b).natAbs = a.natAbs / b.natAbs := Int.natAbs_tdiv a b
  unfold InI64 i64Min i64Max at *
  constructor
  · rintro ⟨hb0, hcase⟩
    refine ⟨hb0, ?_⟩
    by_cases hm1 : b = -1
    · subst hm1
      have hne : a ≠ -9223372036854775808 := by
        rcases hcase with h | h
        · exact h
        · exact absurd rfl h
      rw [Int.tdiv_neg, Int.tdiv_one]
      omega
    · by_cases hp1 : b = 1
      · subst hp1
        rw [Int.tdiv_one]
        omega
      · have h2 : 2 ≤ b.natAbs := by omega
        have hle : a.natAbs / b.natAbs ≤ a.natAbs / 2 := Nat.div_le_div_left h2 (by omega)
        omega
  · rintro ⟨hb0, hrange⟩
    refine ⟨hb0, ?_⟩
    by_cases hm : a = -9223372036854775808
    · right
      intro hbm
      subst hbm hm
      rw [Int.tdiv_neg, Int.tdiv_one] at hrange
      omega
    · left; exact hm

/-! ### Bit-for-bit `BitVec 64` mirrors -/

abbrev I64 := BitVec 64

/-- Bit-level mirror of `checked_add_safe` (signed comparisons on two's-complement words). -/
def checkedAddSafeBV (a b : I64) : Bool :=
  if BitVec.slt 0#64 b then BitVec.sle a (BitVec.intMax 64 - b)
  else if BitVec.slt b 0#64 then BitVec.sle (BitVec.intMin 64 - b) a
  else true

/-- Bit-level mirror of `checked_sub_safe`. -/
def checkedSubSafeBV (a b : I64) : Bool :=
  if BitVec.slt 0#64 b then BitVec.sle (BitVec.intMin 64 + b) a
  else if BitVec.slt b 0#64 then BitVec.sle a (BitVec.intMax 64 + b)
  else true

/-- Bit-level mirror of `checked_div_safe`. -/
def checkedDivSafeBV (a b : I64) : Bool :=
  b != 0#64 && !(a == BitVec.intMin 64 && b == -1#64)

theorem intMax_toInt : (BitVec.intMax 64).toInt = i64Max := by decide
theorem intMin_toInt : (BitVec.intMin 64).toInt = i64Min := by decide
theorem negOne_toInt : (-1#64 : I64).toInt = -1 := by decide

/-- Every machine word denotes an `i64`. -/
theorem toInt_inI64 (x : I64) : InI64 x.toInt := by
  have h1 := BitVec.le_toInt x
  have h2 := @BitVec.toInt_lt 64 x
  unfold InI64 i64Min i64Max
  simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h1 h2
  omega

/-- Wrapping addition is exact when the mathematical sum is an `i64`. -/
theorem toInt_add_exact (x y : I64) (h : InI64 (x.toInt + y.toInt)) :
    (x + y).toInt = x.toInt + y.toInt := by
  apply BitVec.toInt_add_of_not_saddOverflow
  unfold InI64 i64Min i64Max at h
  simp only [BitVec.saddOverflow, Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.reduceSub,
    Int.reducePow, Int.reduceNeg]
  omega

/-- Wrapping subtraction is exact when the mathematical difference is an `i64`. -/
theorem toInt_sub_exact (x y : I64) (h : InI64 (x.toInt - y.toInt)) :
    (x - y).toInt = x.toInt - y.toInt := by
  apply BitVec.toInt_sub_of_not_ssubOverflow
  unfold InI64 i64Min i64Max at h
  simp only [BitVec.ssubOverflow, Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.reduceSub,
    Int.reducePow, Int.reduceNeg]
  omega

theorem slt_toInt (x y : I64) : BitVec.slt x y = decide (x.toInt < y.toInt) := by
  rw [Bool.eq_iff_iff, BitVec.slt_iff_toInt_lt, decide_eq_true_iff]

theorem sle_toInt (x y : I64) : BitVec.sle x y = decide (x.toInt ≤ y.toInt) := by
  rw [Bool.eq_iff_iff, BitVec.sle_iff_toInt_le, decide_eq_true_iff]

/-- The bit-level guard holds iff the mathematical sum of the signed values is an `i64`
(i.e. iff Lean core's `BitVec.saddOverflow` is false). -/
theorem checkedAddSafeBV_iff (a b : I64) :
    checkedAddSafeBV a b = true ↔ InI64 (a.toInt + b.toInt) := by
  have ha := toInt_inI64 a
  have hb := toInt_inI64 b
  unfold checkedAddSafeBV
  simp only [slt_toInt, BitVec.toInt_zero]
  by_cases h1 : 0 < b.toInt
  · have hs : (BitVec.intMax 64 - b).toInt = i64Max - b.toInt := by
      rw [toInt_sub_exact _ _ (by rw [intMax_toInt]; unfold InI64 i64Min i64Max at *; omega),
        intMax_toInt]
    simp only [h1, decide_true, ↓reduceIte, sle_toInt, hs, decide_eq_true_eq]
    unfold InI64 i64Min i64Max at *
    omega
  · by_cases h2 : b.toInt < 0
    · have hs : (BitVec.intMin 64 - b).toInt = i64Min - b.toInt := by
        rw [toInt_sub_exact _ _ (by rw [intMin_toInt]; unfold InI64 i64Min i64Max at *; omega),
          intMin_toInt]
      simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, sle_toInt, hs,
        decide_eq_true_eq]
      unfold InI64 i64Min i64Max at *
      omega
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, true_iff]
      unfold InI64 i64Min i64Max at *
      omega

/-- The bit-level guard holds iff the mathematical difference of the signed values is an `i64`. -/
theorem checkedSubSafeBV_iff (a b : I64) :
    checkedSubSafeBV a b = true ↔ InI64 (a.toInt - b.toInt) := by
  have ha := toInt_inI64 a
  have hb := toInt_inI64 b
  unfold checkedSubSafeBV
  simp only [slt_toInt, BitVec.toInt_zero]
  by_cases h1 : 0 < b.toInt
  · have hs : (BitVec.intMin 64 + b).toInt = i64Min + b.toInt := by
      rw [toInt_add_exact _ _ (by rw [intMin_toInt]; unfold InI64 i64Min i64Max at *; omega),
        intMin_toInt]
    simp only [h1, decide_true, ↓reduceIte, sle_toInt, hs, decide_eq_true_eq]
    unfold InI64 i64Min i64Max at *
    omega
  · by_cases h2 : b.toInt < 0
    · have hs : (BitVec.intMax 64 + b).toInt = i64Max + b.toInt := by
        rw [toInt_add_exact _ _ (by rw [intMax_toInt]; unfold InI64 i64Min i64Max at *; omega),
          intMax_toInt]
      simp only [h1, h2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, sle_toInt, hs,
        decide_eq_true_eq]
      unfold InI64 i64Min i64Max at *
      omega
    · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, true_iff]
      unfold InI64 i64Min i64Max at *
      omega

/-- The bit-level add guard is exactly `¬ BitVec.saddOverflow`. -/
theorem checkedAddSafeBV_eq_not_saddOverflow (a b : I64) :
    checkedAddSafeBV a b = !a.saddOverflow b := by
  rw [Bool.eq_iff_iff, checkedAddSafeBV_iff]
  unfold InI64 i64Min i64Max
  simp only [BitVec.saddOverflow, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Nat.reduceSub, Int.reducePow, Int.reduceNeg]
  omega

/-- The bit-level sub guard is exactly `¬ BitVec.ssubOverflow`. -/
theorem checkedSubSafeBV_eq_not_ssubOverflow (a b : I64) :
    checkedSubSafeBV a b = !a.ssubOverflow b := by
  rw [Bool.eq_iff_iff, checkedSubSafeBV_iff]
  unfold InI64 i64Min i64Max
  simp only [BitVec.ssubOverflow, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not,
    Nat.reduceSub, Int.reducePow, Int.reduceNeg]
  omega

/-- When the guard passes, wrapping machine addition equals exact integer addition. -/
theorem checkedAddSafeBV_exact (a b : I64) (h : checkedAddSafeBV a b = true) :
    (a + b).toInt = a.toInt + b.toInt :=
  toInt_add_exact a b ((checkedAddSafeBV_iff a b).mp h)

/-- When the guard passes, wrapping machine subtraction equals exact integer subtraction. -/
theorem checkedSubSafeBV_exact (a b : I64) (h : checkedSubSafeBV a b = true) :
    (a - b).toInt = a.toInt - b.toInt :=
  toInt_sub_exact a b ((checkedSubSafeBV_iff a b).mp h)

/-- The bit-level div guard computes the `Int`-level guard on the signed values. -/
theorem checkedDivSafeBV_eq_int (a b : I64) :
    checkedDivSafeBV a b = checkedDivSafe a.toInt b.toInt := by
  unfold checkedDivSafeBV checkedDivSafe
  have e1 : (b == 0#64) = (b.toInt == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toInt_inj, BitVec.toInt_zero]
  have e2 : (a == BitVec.intMin 64) = (a.toInt == i64Min) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toInt_inj, intMin_toInt]
  have e3 : (b == -1#64) = (b.toInt == -1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← BitVec.toInt_inj, negOne_toInt]
  simp only [bne, e1, e2, e3]

/-- The bit-level div guard holds iff the divisor is non-zero and Rust's truncating
quotient of the signed values is an `i64`. -/
theorem checkedDivSafeBV_iff (a b : I64) :
    checkedDivSafeBV a b = true ↔ b ≠ 0#64 ∧ InI64 (a.toInt.tdiv b.toInt) := by
  rw [checkedDivSafeBV_eq_int, checkedDivSafe_iff _ _ (toInt_inI64 a) (toInt_inI64 b)]
  have : b.toInt ≠ 0 ↔ b ≠ 0#64 := by
    rw [ne_eq, ne_eq, ← BitVec.toInt_zero (w := 64), BitVec.toInt_inj]
  rw [this]

/-! ### Overflow-free bounded saturating arithmetic (`+|`, `-|`) -/

/-- Mirror of `sat_add_bounded` (early returns become nested `if`s). -/
def satAddBounded (a b lo hi : Int) : Int :=
  if lo > hi then lo
  else if b > 0 ∧ a > i64Max - b then hi
  else if b < 0 ∧ a < i64Min - b then lo
  else
    if a + b < lo then lo else if a + b > hi then hi else a + b

/-- Mirror of `sat_sub_bounded`. -/
def satSubBounded (a b lo hi : Int) : Int :=
  if lo > hi then lo
  else if b > 0 ∧ a < i64Min + b then lo
  else if b < 0 ∧ a > i64Max + b then hi
  else
    if a - b < lo then lo else if a - b > hi then hi else a - b

theorem satAddBounded_in_bounds (a b lo hi : Int) (h : lo ≤ hi) :
    lo ≤ satAddBounded a b lo hi ∧ satAddBounded a b lo hi ≤ hi := by
  unfold satAddBounded
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem satSubBounded_in_bounds (a b lo hi : Int) (h : lo ≤ hi) :
    lo ≤ satSubBounded a b lo hi ∧ satSubBounded a b lo hi ≤ hi := by
  unfold satSubBounded
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- `sat_add_bounded` computes exactly the mathematical clamp of the unbounded sum,
whenever the bounds are themselves `i64` values (overflow is never observable). -/
theorem satAddBounded_eq_clamp (a b lo hi : Int) (hlo : InI64 lo) (hhi : InI64 hi) :
    satAddBounded a b lo hi = clampInt (a + b) lo hi := by
  unfold satAddBounded clampInt
  unfold InI64 i64Min i64Max at *
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> (try split) <;> omega

/-- `sat_sub_bounded` computes exactly the mathematical clamp of the unbounded difference. -/
theorem satSubBounded_eq_clamp (a b lo hi : Int) (hlo : InI64 lo) (hhi : InI64 hi) :
    satSubBounded a b lo hi = clampInt (a - b) lo hi := by
  unfold satSubBounded clampInt
  unfold InI64 i64Min i64Max at *
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> (try split) <;> omega

/-- On the branch where `sat_add_bounded` actually evaluates `a + b`, it cannot overflow. -/
theorem satAddBounded_sum_no_overflow (a b : Int) (ha : InI64 a) (hb : InI64 b)
    (h1 : ¬ (b > 0 ∧ a > i64Max - b)) (h2 : ¬ (b < 0 ∧ a < i64Min - b)) :
    InI64 (a + b) := by
  unfold InI64 i64Min i64Max at *
  omega

/-- On the branch where `sat_sub_bounded` actually evaluates `a - b`, it cannot overflow. -/
theorem satSubBounded_diff_no_overflow (a b : Int) (ha : InI64 a) (hb : InI64 b)
    (h1 : ¬ (b > 0 ∧ a < i64Min + b)) (h2 : ¬ (b < 0 ∧ a > i64Max + b)) :
    InI64 (a - b) := by
  unfold InI64 i64Min i64Max at *
  omega

/-- The saturating result is always a valid `i64` when the bounds are. -/
theorem satAddBounded_in_i64 (a b lo hi : Int) (hlo : InI64 lo) (hhi : InI64 hi) :
    InI64 (satAddBounded a b lo hi) := by
  rw [satAddBounded_eq_clamp a b lo hi hlo hhi]
  unfold clampInt
  unfold InI64 at *
  split <;> (try split) <;> (try split) <;> omega

theorem satSubBounded_in_i64 (a b lo hi : Int) (hlo : InI64 lo) (hhi : InI64 hi) :
    InI64 (satSubBounded a b lo hi) := by
  rw [satSubBounded_eq_clamp a b lo hi hlo hhi]
  unfold clampInt
  unfold InI64 at *
  split <;> (try split) <;> (try split) <;> omega

/-! ## 64-region NavMap BFS frontier iteration

`adj r` is the open-neighbor mask of region `r` (as passed to `nav_can_step` /
`nav_frontier_step`). A BFS round unions the open-neighbor masks of every region in the
current frontier into the visited mask, exactly as the runtime does with
`nav_frontier_step(visited, open_neighbors)`.
-/

/-- Mirror of `nav_frontier_step(visited_mask, open_neighbors_mask)`. -/
def navFrontierUnion (visited openNeighbors : Mask64) : Mask64 :=
  visited ||| openNeighbors

/-- Mirror of `nav_can_step(from, to, open_neighbors_mask)`. -/
def navCanStep (fromRegion toRegion : Nat) (openNeighbors : Mask64) : Bool :=
  decide (fromRegion < 64) && decide (toRegion < 64) && openNeighbors.getLsbD toRegion

/-- Union of `adj r` over every region `r < n` set in `frontier`. -/
def navNeighborsUpTo (adj : Nat → Mask64) (frontier : Mask64) : Nat → Mask64
  | 0 => 0#64
  | n + 1 => navNeighborsUpTo adj frontier n ||| (if frontier.getLsbD n then adj n else 0#64)

/-- All open neighbors of all 64 regions of the frontier. -/
def navNeighbors (adj : Nat → Mask64) (frontier : Mask64) : Mask64 :=
  navNeighborsUpTo adj frontier 64

/-- One BFS round. -/
def navFrontierStep (adj : Nat → Mask64) (visited : Mask64) : Mask64 :=
  navFrontierUnion visited (navNeighbors adj visited)

/-- `k` BFS rounds starting from `start`. -/
def navReachIter (adj : Nat → Mask64) (start : Mask64) : Nat → Mask64
  | 0 => start
  | k + 1 => navFrontierStep adj (navReachIter adj start k)

/-- A genuine NavMap path in the adjacency relation `adj`. -/
inductive NavPath (adj : Nat → Mask64) : Nat → Nat → Prop where
  | refl (r : Nat) : NavPath adj r r
  | step {r m t : Nat} : NavPath adj r m → (adj m).getLsbD t = true → NavPath adj r t

theorem getLsbD_navNeighborsUpTo (adj : Nat → Mask64) (f : Mask64) (n k : Nat) :
    (navNeighborsUpTo adj f n).getLsbD k = true ↔
      ∃ r, r < n ∧ f.getLsbD r = true ∧ (adj r).getLsbD k = true := by
  induction n with
  | zero =>
    simp only [navNeighborsUpTo, BitVec.getLsbD_zero, Bool.false_eq_true, false_iff]
    rintro ⟨r, hr, _⟩
    omega
  | succ n ih =>
    simp only [navNeighborsUpTo, BitVec.getLsbD_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨r, hr, h1, h2⟩ | h)
      · exact ⟨r, by omega, h1, h2⟩
      · by_cases hf : f.getLsbD n = true
        · simp only [hf, ite_true] at h
          exact ⟨n, by omega, hf, h⟩
        · simp [hf] at h
    · rintro ⟨r, hr, h1, h2⟩
      by_cases hrn : r = n
      · subst hrn
        right
        simp only [h1, ite_true]
        exact h2
      · left
        exact ⟨r, by omega, h1, h2⟩

theorem getLsbD_navNeighbors (adj : Nat → Mask64) (f : Mask64) (k : Nat) :
    (navNeighbors adj f).getLsbD k = true ↔
      ∃ r, f.getLsbD r = true ∧ (adj r).getLsbD k = true := by
  unfold navNeighbors
  rw [getLsbD_navNeighborsUpTo]
  constructor
  · rintro ⟨r, _, h1, h2⟩
    exact ⟨r, h1, h2⟩
  · rintro ⟨r, h1, h2⟩
    exact ⟨r, BitVec.lt_of_getLsbD h1, h1, h2⟩

theorem getLsbD_navFrontierStep (adj : Nat → Mask64) (v : Mask64) (k : Nat) :
    (navFrontierStep adj v).getLsbD k = true ↔
      v.getLsbD k = true ∨ ∃ r, v.getLsbD r = true ∧ (adj r).getLsbD k = true := by
  unfold navFrontierStep navFrontierUnion
  rw [BitVec.getLsbD_or, Bool.or_eq_true, getLsbD_navNeighbors]

/-- Monotonicity (one round): BFS never forgets a visited region. -/
theorem navFrontierStep_mono (adj : Nat → Mask64) (v : Mask64) :
    bitsetSubset v (navFrontierStep adj v) = true := by
  unfold navFrontierStep navFrontierUnion
  exact bitsetSubset_union_left _ _

theorem navReachIter_succ_mono (adj : Nat → Mask64) (start : Mask64) (k : Nat) :
    bitsetSubset (navReachIter adj start k) (navReachIter adj start (k + 1)) = true :=
  navFrontierStep_mono adj _

/-- Monotonicity (any number of rounds). -/
theorem navReachIter_mono (adj : Nat → Mask64) (start : Mask64) {k k' : Nat} (h : k ≤ k') :
    bitsetSubset (navReachIter adj start k) (navReachIter adj start k') = true := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact bitsetSubset_refl _
  | succ d ih =>
    exact bitsetSubset_trans _ _ _ (ih (by omega)) (navReachIter_succ_mono adj start (k + d))

/-- Bitwise form of monotonicity. -/
theorem navReachIter_mono_bit (adj : Nat → Mask64) (start : Mask64) {k k' i : Nat}
    (h : k ≤ k') (hi : (navReachIter adj start k).getLsbD i = true) :
    (navReachIter adj start k').getLsbD i = true := by
  induction k' with
  | zero =>
    have : k = 0 := by omega
    subst this
    exact hi
  | succ k' ih =>
    by_cases hk : k = k' + 1
    · subst hk
      exact hi
    · have := ih (by omega)
      show (navFrontierStep adj (navReachIter adj start k')).getLsbD i = true
      rw [getLsbD_navFrontierStep]
      exact Or.inl this

/-- Reflexivity: every start region is in every BFS iterate. -/
theorem navReachIter_refl (adj : Nat → Mask64) (start : Mask64) (k : Nat) :
    bitsetSubset start (navReachIter adj start k) = true :=
  navReachIter_mono adj start (Nat.zero_le k)

theorem navReachIter_refl_bit (adj : Nat → Mask64) (start : Mask64) (k i : Nat)
    (h : start.getLsbD i = true) : (navReachIter adj start k).getLsbD i = true :=
  navReachIter_mono_bit adj start (Nat.zero_le k) h

/-- Soundness: every region set in a BFS iterate is reachable by a real `adj`-path
from some start region. -/
theorem navReachIter_sound (adj : Nat → Mask64) (start : Mask64) :
    ∀ (k t : Nat), (navReachIter adj start k).getLsbD t = true →
      ∃ r, start.getLsbD r = true ∧ NavPath adj r t := by
  intro k
  induction k with
  | zero =>
    intro t h
    exact ⟨t, h, NavPath.refl t⟩
  | succ k ih =>
    intro t h
    have h' : (navFrontierStep adj (navReachIter adj start k)).getLsbD t = true := h
    rw [getLsbD_navFrontierStep] at h'
    rcases h' with h1 | ⟨m, hm, hadj⟩
    · exact ih t h1
    · obtain ⟨r, hr, hpath⟩ := ih m hm
      exact ⟨r, hr, NavPath.step hpath hadj⟩

/-- Completeness: every region reachable from a start region is eventually found by BFS. -/
theorem navReachIter_complete (adj : Nat → Mask64) (start : Mask64) {r t : Nat}
    (hpath : NavPath adj r t) (hr : start.getLsbD r = true) :
    ∃ k, (navReachIter adj start k).getLsbD t = true := by
  induction hpath with
  | refl => exact ⟨0, hr⟩
  | step _ hadj ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    show (navFrontierStep adj (navReachIter adj start k)).getLsbD _ = true
    rw [getLsbD_navFrontierStep]
    exact Or.inr ⟨_, hk, hadj⟩

/-- A single `nav_can_step` edge is a genuine one-step NavMap path. -/
theorem navCanStep_path (adj : Nat → Mask64) (r t : Nat)
    (h : navCanStep r t (adj r) = true) : NavPath adj r t := by
  unfold navCanStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact NavPath.step (NavPath.refl r) h.2

/-! ## Extended Kernel Primitives (Issue #22)

Mirrors the 20 new Anneal-verified primitives in `crates/jaquay-kernel/src/v1.rs`:
- Packed 15-bit return address codec (`ret_addr_*`)
- Exact bounded signed 64-bit arithmetic (`checked_{add,sub,mul}_in_bounds`, `checked_mul_safe`,
  plus `checked_div_bounded` / `checked_rem_bounded` soundness)
- 4-word `BitSet256` frame preservation and set algebra
- Exact overflow-free rational and sound unit-interval threshold verdicts
-/

/-! ### Packed 15-Bit Return-Address Codec -/

def retAddrValid (nodeId stmtIdx : Nat) : Bool :=
  decide (nodeId < 256) && decide (stmtIdx < 128)

def encodeRetAddrRaw (nodeId stmtIdx : Nat) : Nat :=
  (nodeId % 256) * 128 + (stmtIdx % 128)

def decodeRetAddrNode (retAddr : Nat) : Nat :=
  (retAddr % 32768) / 128

def decodeRetAddrStmt (retAddr : Nat) : Nat :=
  retAddr % 128

theorem encodeRetAddrRaw_lt_bound (nodeId stmtIdx : Nat) :
    encodeRetAddrRaw nodeId stmtIdx < 32768 := by
  unfold encodeRetAddrRaw
  omega

theorem decodeRetAddr_encode_roundtrip (nodeId stmtIdx : Nat)
    (hn : nodeId < 256) (hs : stmtIdx < 128) :
    decodeRetAddrNode (encodeRetAddrRaw nodeId stmtIdx) = nodeId ∧
    decodeRetAddrStmt (encodeRetAddrRaw nodeId stmtIdx) = stmtIdx := by
  unfold decodeRetAddrNode decodeRetAddrStmt encodeRetAddrRaw
  omega

theorem encodeRetAddr_decode_roundtrip (retAddr : Nat) :
    encodeRetAddrRaw (decodeRetAddrNode retAddr) (decodeRetAddrStmt retAddr) =
      retAddr % 32768 := by
  unfold encodeRetAddrRaw decodeRetAddrNode decodeRetAddrStmt
  omega

/-! ### Checked Signed 64-Bit Multiplication & Bounded Arithmetic -/

def checkedMulSafe (a b : Int) : Bool :=
  decide (i64Min ≤ a * b) && decide (a * b ≤ i64Max)

def checkedAddInBounds (a b lo hi : Int) : Bool :=
  decide (lo ≤ hi) && decide (lo ≤ a + b) && decide (a + b ≤ hi)

def checkedSubInBounds (a b lo hi : Int) : Bool :=
  decide (lo ≤ hi) && decide (lo ≤ a - b) && decide (a - b ≤ hi)

def checkedMulInBounds (a b lo hi : Int) : Bool :=
  decide (lo ≤ hi) && decide (lo ≤ a * b) && decide (a * b ≤ hi)

def checkedDivBounded (a b lo hi : Int) : Option Int :=
  if decide (lo ≤ hi) && checkedDivSafe a b then
    let q := a.tdiv b
    if decide (lo ≤ q) && decide (q ≤ hi) then some q else none
  else none

def checkedRemBounded (a b lo hi : Int) : Option Int :=
  if decide (lo ≤ hi) && checkedDivSafe a b then
    let r := a.tmod b
    if decide (lo ≤ r) && decide (r ≤ hi) then some r else none
  else none

theorem checkedMulSafe_iff (a b : Int) :
    checkedMulSafe a b = true ↔ InI64 (a * b) := by
  unfold checkedMulSafe InI64
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem checkedAddInBounds_iff (a b lo hi : Int) :
    checkedAddInBounds a b lo hi = true ↔ lo ≤ hi ∧ lo ≤ a + b ∧ a + b ≤ hi := by
  unfold checkedAddInBounds
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem checkedSubInBounds_iff (a b lo hi : Int) :
    checkedSubInBounds a b lo hi = true ↔ lo ≤ hi ∧ lo ≤ a - b ∧ a - b ≤ hi := by
  unfold checkedSubInBounds
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem checkedMulInBounds_iff (a b lo hi : Int) :
    checkedMulInBounds a b lo hi = true ↔ lo ≤ hi ∧ lo ≤ a * b ∧ a * b ≤ hi := by
  unfold checkedMulInBounds
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

theorem checkedMulInBounds_implies_inI64 (a b lo hi : Int)
    (hlo : InI64 lo) (hhi : InI64 hi) (h : checkedMulInBounds a b lo hi = true) :
    InI64 (a * b) := by
  rw [checkedMulInBounds_iff] at h
  unfold InI64 at *
  omega

theorem checkedDivBounded_sound (a b lo hi q : Int)
    (ha : InI64 a) (hb : InI64 b)
    (h : checkedDivBounded a b lo hi = some q) :
    b ≠ 0 ∧ InI64 q ∧ lo ≤ q ∧ q ≤ hi ∧ q = a.tdiv b := by
  unfold checkedDivBounded at h
  by_cases hcond : (decide (lo ≤ hi) && checkedDivSafe a b) = true
  · simp only [hcond, ↓reduceIte] at h
    by_cases hr : (decide (lo ≤ a.tdiv b) && decide (a.tdiv b ≤ hi)) = true
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hr
      have hdiv := (checkedDivSafe_iff a b ha hb).mp hcond.2
      exact ⟨hdiv.1, hdiv.2, hr.1, hr.2, rfl⟩
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · simp only [hcond, ↓reduceIte, reduceCtorEq] at h

theorem checkedRemBounded_sound (a b lo hi r : Int)
    (ha : InI64 a) (hb : InI64 b) (hlo : InI64 lo) (hhi : InI64 hi)
    (h : checkedRemBounded a b lo hi = some r) :
    b ≠ 0 ∧ InI64 r ∧ lo ≤ r ∧ r ≤ hi ∧ r = a.tmod b := by
  unfold checkedRemBounded at h
  by_cases hcond : (decide (lo ≤ hi) && checkedDivSafe a b) = true
  · simp only [hcond, ↓reduceIte] at h
    by_cases hr : (decide (lo ≤ a.tmod b) && decide (a.tmod b ≤ hi)) = true
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond hr
      have hdiv := (checkedDivSafe_iff a b ha hb).mp hcond.2
      have hrI64 : InI64 (a.tmod b) := by
        unfold InI64 at *
        omega
      exact ⟨hdiv.1, hrI64, hr.1, hr.2, rfl⟩
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
  · simp only [hcond, ↓reduceIte, reduceCtorEq] at h

/-! ### 4-Word `BitSet256` Frame Preservation & Set Algebra -/

structure BitSet256 where
  w0 : Mask64
  w1 : Mask64
  w2 : Mask64
  w3 : Mask64
  deriving DecidableEq, Repr

def bitset256IsEmpty (s : BitSet256) : Bool :=
  (s.w0 ||| s.w1 ||| s.w2 ||| s.w3) == 0#64

def bitset256Contains (s : BitSet256) (idx : Nat) : Bool :=
  if idx < 64 then s.w0.getLsbD idx
  else if idx < 128 then s.w1.getLsbD (idx - 64)
  else if idx < 192 then s.w2.getLsbD (idx - 128)
  else if idx < 256 then s.w3.getLsbD (idx - 192)
  else false

def bitset256Subset (a b : BitSet256) : Bool :=
  ((a.w0 &&& ~~~b.w0) ||| (a.w1 &&& ~~~b.w1) |||
   (a.w2 &&& ~~~b.w2) ||| (a.w3 &&& ~~~b.w3)) == 0#64

def bitset256Intersects (a b : BitSet256) : Bool :=
  ((a.w0 &&& b.w0) ||| (a.w1 &&& b.w1) |||
   (a.w2 &&& b.w2) ||| (a.w3 &&& b.w3)) != 0#64

def bitset256FramePreserved (p q m : BitSet256) : Bool :=
  (((p.w0 ^^^ q.w0) &&& ~~~m.w0) ||| ((p.w1 ^^^ q.w1) &&& ~~~m.w1) |||
   ((p.w2 ^^^ q.w2) &&& ~~~m.w2) ||| ((p.w3 ^^^ q.w3) &&& ~~~m.w3)) == 0#64

def bitset256ApplyMasked (p next m : BitSet256) : BitSet256 :=
  { w0 := applyMaskedUpdate p.w0 next.w0 m.w0
    w1 := applyMaskedUpdate p.w1 next.w1 m.w1
    w2 := applyMaskedUpdate p.w2 next.w2 m.w2
    w3 := applyMaskedUpdate p.w3 next.w3 m.w3 }

theorem bv64_or_eq_zero_iff (x y : Mask64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i _
    · have hi := congrArg (fun v => BitVec.getLsbD v i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]
      exact hi.1
    · have hi := congrArg (fun v => BitVec.getLsbD v i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi
      rw [BitVec.getLsbD_zero]
      exact hi.2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem bitset256Contains_oob (s : BitSet256) (idx : Nat) (h : 256 ≤ idx) :
    bitset256Contains s idx = false := by
  unfold bitset256Contains
  have h1 : ¬ idx < 64 := by omega
  have h2 : ¬ idx < 128 := by omega
  have h3 : ¬ idx < 192 := by omega
  have h4 : ¬ idx < 256 := by omega
  simp [h1, h2, h3, h4]

theorem bitset256FramePreserved_eq_words (p q m : BitSet256) :
    bitset256FramePreserved p q m = true ↔
      framePreserved p.w0 q.w0 m.w0 = true ∧
      framePreserved p.w1 q.w1 m.w1 = true ∧
      framePreserved p.w2 q.w2 m.w2 = true ∧
      framePreserved p.w3 q.w3 m.w3 = true := by
  unfold bitset256FramePreserved framePreserved
  simp only [beq_iff_eq, bv64_or_eq_zero_iff, and_assoc]

theorem bitset256FramePreserved_applyMasked (p next m : BitSet256) :
    bitset256FramePreserved p (bitset256ApplyMasked p next m) m = true := by
  rw [bitset256FramePreserved_eq_words]
  exact ⟨framePreserved_applyMasked p.w0 next.w0 m.w0,
         framePreserved_applyMasked p.w1 next.w1 m.w1,
         framePreserved_applyMasked p.w2 next.w2 m.w2,
         framePreserved_applyMasked p.w3 next.w3 m.w3⟩

theorem bitset256Subset_iff (a b : BitSet256) :
    bitset256Subset a b = true ↔
      ∀ i, bitset256Contains a i = true → bitset256Contains b i = true := by
  have hwords : bitset256Subset a b = true ↔
      bitsetSubset a.w0 b.w0 = true ∧ bitsetSubset a.w1 b.w1 = true ∧
      bitsetSubset a.w2 b.w2 = true ∧ bitsetSubset a.w3 b.w3 = true := by
    unfold bitset256Subset bitsetSubset
    simp only [beq_iff_eq, bv64_or_eq_zero_iff, and_assoc]
  rw [hwords]
  simp only [bitsetSubset_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ i hi
    unfold bitset256Contains at hi ⊢
    split at hi
    · rename_i hc; simp only [hc, ↓reduceIte]; exact h0 i hi
    · split at hi
      · rename_i hc1 hc2; simp only [hc1, hc2, ↓reduceIte]; exact h1 _ hi
      · split at hi
        · rename_i hc1 hc2 hc3; simp only [hc1, hc2, hc3, ↓reduceIte]; exact h2 _ hi
        · split at hi
          · rename_i hc1 hc2 hc3 hc4; simp only [hc1, hc2, hc3, hc4, ↓reduceIte]; exact h3 _ hi
          · cases hi
  · intro hall
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      have hlt : i < 64 := BitVec.lt_of_getLsbD hi
      have := hall i (by unfold bitset256Contains; simp [hlt, hi])
      unfold bitset256Contains at this; simp [hlt] at this; exact this
    · intro i hi
      have hlt : i < 64 := BitVec.lt_of_getLsbD hi
      have hge : ¬ (i + 64 < 64) := by omega
      have hlt2 : i + 64 < 128 := by omega
      have := hall (i + 64) (by unfold bitset256Contains; simp [hge, hlt2, hi])
      unfold bitset256Contains at this; simp [hge, hlt2] at this; exact this
    · intro i hi
      have hlt : i < 64 := BitVec.lt_of_getLsbD hi
      have h1 : ¬ (i + 128 < 64) := by omega
      have h2 : ¬ (i + 128 < 128) := by omega
      have h3 : i + 128 < 192 := by omega
      have := hall (i + 128) (by unfold bitset256Contains; simp [h1, h2, h3, hi])
      unfold bitset256Contains at this; simp [h1, h2, h3] at this; exact this
    · intro i hi
      have hlt : i < 64 := BitVec.lt_of_getLsbD hi
      have h1 : ¬ (i + 192 < 64) := by omega
      have h2 : ¬ (i + 192 < 128) := by omega
      have h3 : ¬ (i + 192 < 192) := by omega
      have h4 : i + 192 < 256 := by omega
      have := hall (i + 192) (by unfold bitset256Contains; simp [h1, h2, h3, h4, hi])
      unfold bitset256Contains at this; simp [h1, h2, h3, h4] at this; exact this

/-! ### Exact Overflow-Free `u64` Rational & Unit-Interval Verdicts -/

def ratU64InUnit (num den : Nat) : Bool :=
  decide (den ≠ 0) && decide (num ≤ den)

def ratU64Le (n1 d1 n2 d2 : Nat) : Bool :=
  if d1 == 0 || d2 == 0 then false else decide (n1 * d2 ≤ n2 * d1)

def ratU64Lt (n1 d1 n2 d2 : Nat) : Bool :=
  if d1 == 0 || d2 == 0 then false else decide (n1 * d2 < n2 * d1)

def ratU64Eq (n1 d1 n2 d2 : Nat) : Bool :=
  if d1 == 0 || d2 == 0 then false else decide (n1 * d2 = n2 * d1)

def ratIntervalValidU64 (loN loD hiN hiD : Nat) : Bool :=
  if loD == 0 || hiD == 0 then false
  else decide (loN ≤ loD) && decide (hiN ≤ hiD) && decide (loN * hiD ≤ hiN * loD)

def ratIntervalGeVerdictU64 (loN loD hiN hiD tN tD : Nat) : Nat :=
  if loD == 0 || hiD == 0 || tD == 0 then 0
  else if loN > loD || hiN > hiD || loN * hiD > hiN * loD then 0
  else if tN * loD ≤ loN * tD then 1
  else if hiN * tD < tN * hiD then 2
  else 3

def ratIntervalLeVerdictU64 (loN loD hiN hiD tN tD : Nat) : Nat :=
  if loD == 0 || hiD == 0 || tD == 0 then 0
  else if loN > loD || hiN > hiD || loN * hiD > hiN * loD then 0
  else if hiN * tD ≤ tN * hiD then 1
  else if tN * loD < loN * tD then 2
  else 3

/-- Exact rational cross-multiplication transitivity (`a/b ≤ c/d ∧ c/d ≤ e/f → a/b ≤ e/f`). -/
theorem nat_rat_le_trans {a b c d e f : Nat} (hd : 0 < d)
    (h1 : a * d ≤ c * b) (h2 : c * f ≤ e * d) :
    a * f ≤ e * b := by
  have h1' : a * d * f ≤ c * b * f := Nat.mul_le_mul_right f h1
  have h2' : c * f * b ≤ e * d * b := Nat.mul_le_mul_right b h2
  have heq1 : a * d * f = (a * f) * d := by rw [Nat.mul_right_comm]
  have heq2 : c * b * f = c * f * b := by rw [Nat.mul_right_comm]
  have heq3 : e * d * b = (e * b) * d := by rw [Nat.mul_right_comm]
  rw [heq1, heq2] at h1'
  rw [heq3] at h2'
  have hcomb : (a * f) * d ≤ (e * b) * d := Nat.le_trans h1' h2'
  exact Nat.le_of_mul_le_mul_right hcomb hd

/-- Exact rational cross-multiplication strict transitivity (`a/b ≤ c/d ∧ c/d < e/f → a/b < e/f`). -/
theorem nat_rat_lt_of_le_of_lt {a b c d e f : Nat} (hb : 0 < b)
    (h1 : a * d ≤ c * b) (h2 : c * f < e * d) :
    a * f < e * b := by
  have h1' : a * d * f ≤ c * b * f := Nat.mul_le_mul_right f h1
  have h2' : c * f * b < e * d * b := Nat.mul_lt_mul_of_pos_right h2 hb
  have heq1 : a * d * f = (a * f) * d := by rw [Nat.mul_right_comm]
  have heq2 : c * b * f = c * f * b := by rw [Nat.mul_right_comm]
  have heq3 : e * d * b = (e * b) * d := by rw [Nat.mul_right_comm]
  rw [heq1, heq2] at h1'
  rw [heq3] at h2'
  have hcomb : (a * f) * d < (e * b) * d := Nat.lt_of_le_of_lt h1' h2'
  exact Nat.lt_of_mul_lt_mul_right hcomb

/-- Exact rational strict-then-weak transitivity (`a/b < c/d ∧ c/d ≤ e/f → a/b < e/f`). -/
theorem nat_rat_lt_of_lt_of_le {a b c d e f : Nat} (hf : 0 < f)
    (h1 : a * d < c * b) (h2 : c * f ≤ e * d) :
    a * f < e * b := by
  have h1' : a * d * f < c * b * f := Nat.mul_lt_mul_of_pos_right h1 hf
  have h2' : c * f * b ≤ e * d * b := Nat.mul_le_mul_right b h2
  have heq1 : a * d * f = (a * f) * d := by rw [Nat.mul_right_comm]
  have heq2 : c * b * f = c * f * b := by rw [Nat.mul_right_comm]
  have heq3 : e * d * b = (e * b) * d := by rw [Nat.mul_right_comm]
  rw [heq1, heq2] at h1'
  rw [heq3] at h2'
  have hcomb : (a * f) * d < (e * b) * d := Nat.lt_of_lt_of_le h1' h2'
  exact Nat.lt_of_mul_lt_mul_right hcomb

theorem ratIntervalGeVerdict_pass_sound (loN loD hiN hiD tN tD pN pD : Nat)
    (hv : ratIntervalGeVerdictU64 loN loD hiN hiD tN tD = 1)
    (hlo : loN * pD ≤ pN * loD) :
    tN * pD ≤ pN * tD := by
  unfold ratIntervalGeVerdictU64 at hv
  by_cases h0 : (loD == 0 || hiD == 0 || tD == 0) = true
  · simp [h0] at hv
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hv
    have hloD : 0 < loD := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0; omega
    by_cases hinv : (decide (loN > loD) || decide (hiN > hiD) || decide (loN * hiD > hiN * loD)) = true
    · simp [hinv] at hv
    · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases hp : tN * loD ≤ loN * tD
      · exact nat_rat_le_trans hloD hp hlo
      · simp only [hp, ↓reduceIte] at hv
        split at hv <;> omega

theorem ratIntervalGeVerdict_fail_sound (loN loD hiN hiD tN tD pN pD : Nat)
    (hpD : 0 < pD)
    (hv : ratIntervalGeVerdictU64 loN loD hiN hiD tN tD = 2)
    (hhi : pN * hiD ≤ hiN * pD) :
    pN * tD < tN * pD := by
  unfold ratIntervalGeVerdictU64 at hv
  by_cases h0 : (loD == 0 || hiD == 0 || tD == 0) = true
  · simp [h0] at hv
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hv
    have hhiD : 0 < hiD := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0; omega
    by_cases hinv : (decide (loN > loD) || decide (hiN > hiD) || decide (loN * hiD > hiN * loD)) = true
    · simp [hinv] at hv
    · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases hp : tN * loD ≤ loN * tD
      · simp [hp] at hv
      · simp only [hp, ↓reduceIte] at hv
        by_cases hf : hiN * tD < tN * hiD
        · exact nat_rat_lt_of_le_of_lt hpD hhi hf
        · simp [hf] at hv

theorem ratIntervalLeVerdict_pass_sound (loN loD hiN hiD tN tD pN pD : Nat)
    (hv : ratIntervalLeVerdictU64 loN loD hiN hiD tN tD = 1)
    (hhi : pN * hiD ≤ hiN * pD) :
    pN * tD ≤ tN * pD := by
  unfold ratIntervalLeVerdictU64 at hv
  by_cases h0 : (loD == 0 || hiD == 0 || tD == 0) = true
  · simp [h0] at hv
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hv
    have hhiD : 0 < hiD := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0; omega
    by_cases hinv : (decide (loN > loD) || decide (hiN > hiD) || decide (loN * hiD > hiN * loD)) = true
    · simp [hinv] at hv
    · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases hp : hiN * tD ≤ tN * hiD
      · exact nat_rat_le_trans hhiD hhi hp
      · simp only [hp, ↓reduceIte] at hv
        split at hv <;> omega

theorem ratIntervalLeVerdict_fail_sound (loN loD hiN hiD tN tD pN pD : Nat)
    (hpD : 0 < pD)
    (hv : ratIntervalLeVerdictU64 loN loD hiN hiD tN tD = 2)
    (hlo : loN * pD ≤ pN * loD) :
    tN * pD < pN * tD := by
  unfold ratIntervalLeVerdictU64 at hv
  by_cases h0 : (loD == 0 || hiD == 0 || tD == 0) = true
  · simp [h0] at hv
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hv
    have hloD : 0 < loD := by
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h0; omega
    by_cases hinv : (decide (loN > loD) || decide (hiN > hiD) || decide (loN * hiD > hiN * loD)) = true
    · simp [hinv] at hv
    · simp only [hinv, Bool.false_eq_true, ↓reduceIte] at hv
      by_cases hp : hiN * tD ≤ tN * hiD
      · simp [hp] at hv
      · simp only [hp, ↓reduceIte] at hv
        by_cases hf : tN * loD < loN * tD
        · exact nat_rat_lt_of_lt_of_le hpD hf hlo
        · simp [hf] at hv

end JaquayMetatheory.Kernel
