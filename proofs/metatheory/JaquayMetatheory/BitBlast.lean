import Lean

/-!
# Kernel-checked bit-blasting for `BitVec 64`

`bv_decide` discharges goals by running a SAT solver and then trusting the *compiled*
LRAT checker through an auxiliary `*._native.bv_decide.ax_*` axiom. To keep every
metatheory theorem dependent ONLY on Lean's standard kernel axioms
(`propext`, `Quot.sound`, `Classical.choice`), we instead prove bit-vector identities by
explicit per-bit extensionality (`BitVec.eq_of_getLsbD_eq`), expanding `∀ i < 64` into 64
concrete bit positions and normalising each one with `simp` — every step is replayed by the
Lean kernel.
-/

namespace JaquayMetatheory.BitBlast

open Lean Elab Tactic Meta

/-- Collect the `BitVec.getLsbD x i` atoms of a Boolean goal. -/
partial def collectBitAtoms (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.isAppOfArity ``BitVec.getLsbD 3 then
    if acc.contains e then acc else acc.push e
  else
    match e with
    | .app f a => collectBitAtoms a (collectBitAtoms f acc)
    | .mdata _ b => collectBitAtoms b acc
    | _ => acc

/-- `bool_tauto`: close a propositional goal over bit atoms `x.getLsbD i` by abstracting
every atom as a universally quantified `Bool` and deciding the resulting closed formula
with `decide` (kernel evaluation, at most `2^k` cases for `k` atoms). -/
elab "bool_tauto" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let atoms := collectBitAtoms t #[]
    let args := atoms.map fun a => ({ expr := a } : GeneralizeArg)
    let (fvars, g') ← g.generalize args
    let (_, g'') ← g'.revert fvars
    replaceMainGoal [g'']
  evalTactic (← `(tactic| decide))

/-- The low nibble of a word, as a natural number. -/
theorem nib_toNat (s : BitVec 64) : (s &&& 0xF#64).toNat = s.toNat % 16 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 4

theorem nib_eq_iff (s : BitVec 64) (k : Nat) (hk : k < 16) :
    (s &&& 0xF#64 = BitVec.ofNat 64 k) ↔ s.toNat % 16 = k := by
  rw [BitVec.toNat_eq, nib_toNat, BitVec.toNat_ofNat]
  omega

theorem nib_beq (s : BitVec 64) (k : Nat) (hk : k < 16) :
    (s &&& 0xF#64 == BitVec.ofNat 64 k) = decide (s.toNat % 16 = k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, nib_eq_iff s k hk]

theorem nib_of_eq (s : BitVec 64) (k : Nat) (hk : k < 16)
    (h : s &&& 0xF#64 = BitVec.ofNat 64 k) : s.toNat % 16 = k :=
  (nib_eq_iff s k hk).mp h

theorem nib_lt_iff (s : BitVec 64) (k : Nat) (hk : k < 16) :
    (s &&& 0xF#64) < BitVec.ofNat 64 k ↔ s.toNat % 16 < k := by
  rw [BitVec.lt_def, nib_toNat, BitVec.toNat_ofNat]
  omega

theorem nib_le_iff (s : BitVec 64) (k : Nat) (hk : k < 16) :
    (s &&& 0xF#64) ≤ BitVec.ofNat 64 k ↔ s.toNat % 16 ≤ k := by
  rw [BitVec.le_def, nib_toNat, BitVec.toNat_ofNat]
  omega

theorem le_nib_iff (s : BitVec 64) (k : Nat) (hk : k < 16) :
    BitVec.ofNat 64 k ≤ (s &&& 0xF#64) ↔ k ≤ s.toNat % 16 := by
  rw [BitVec.le_def, nib_toNat, BitVec.toNat_ofNat]
  omega

theorem lt_nib_iff (s : BitVec 64) (k : Nat) (hk : k < 16) :
    BitVec.ofNat 64 k < (s &&& 0xF#64) ↔ k < s.toNat % 16 := by
  rw [BitVec.lt_def, nib_toNat, BitVec.toNat_ofNat]
  omega

/-- Bits `0..3` of a word are the bits of its low nibble. -/
theorem nib_bit (s : BitVec 64) (j : Nat) (hj : j < 4) :
    s.getLsbD j = (s.toNat % 16).testBit j := by
  rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, BitVec.testBit_toNat]
  simp [hj]

/-- `s >>> k = 0` means every bit at position `≥ k` is clear. -/
theorem ushr_zero_bit (s : BitVec 64) (k : Nat) (h : s >>> k = 0#64) (i : Nat) (hi : k ≤ i) :
    s.getLsbD i = false := by
  have := congrArg (fun x => x.getLsbD (i - k)) h
  simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at this
  rwa [Nat.add_sub_cancel' hi] at this

/-- `bits [facts]`: prove a `BitVec 64` equality by checking all 64 bit positions. -/
syntax "bits" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| bits [$ts,*]) => `(tactic| (
      apply BitVec.eq_of_getLsbD_eq
      simp only [Nat.forall_lt_succ_right, Nat.not_lt_zero, false_implies, implies_true, true_and]
      and_intros <;>
      simp (config := { decide := true }) only [BitVec.getLsbD_and, BitVec.getLsbD_or,
        BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero, BitVec.getLsbD_of_ge, Nat.testBit,
        Nat.reduceShiftRight, Nat.reduceAnd, Nat.reduceLT, Nat.reduceAdd, Nat.reduceSub,
        Nat.reduceMod, Nat.reduceBNe, Nat.reduceLeDiff, decide_true, decide_false,
        Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and, Bool.or_false,
        Bool.false_or, Bool.not_true, Bool.not_false, Bool.or_true, Bool.true_or, Bool.and_self,
        Bool.or_self, Bool.not_not, Bool.and_not_self, Bool.not_and_self, Bool.xor_self,
        Bool.xor_false, Bool.false_xor, bne_self_eq_false, $ts,*] <;>
      bool_tauto))

/-- `nibsimp [facts]`: resolve `if (s &&& 0xF) == k` branches from a known nibble value. -/
syntax "nibsimp" "[" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| nibsimp [$ts,*] $[$loc]?) => `(tactic|
      simp only [nib_beq, nib_eq_iff, eq_self_iff_true, Nat.reduceLT, Nat.reduceEqDiff,
        Nat.reduceAdd, Nat.reduceSub, decide_true, decide_false, ite_true, ite_false,
        Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_false,
        Bool.false_or, Bool.true_or, Bool.or_true, beq_iff_eq, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, $ts,*] $[$loc]?)

end JaquayMetatheory.BitBlast
