import JaquayMetatheory.Temporal
import JaquayMetatheory.Oracle

/-!
# Proof-Carrying Verified Certificate Checker (Issue #21)

Pure, `IO`-free, zero-`import Lean`, zero-Mathlib executable certificate checkers
over finite graphs, MDPs/DTMCs, and absorbing Markov chains, paired with
machine-proved soundness theorems:

1. **Inductive Safety (`checkSafetyCert`, `checkSafetyCert_sound`)** and
   **Finite Trace Refutation (`checkSafetyRefutationCert`, `checkSafetyRefutationCert_sound`)**:
   proves `SafetyInvariant` (or `¬ SafetyInvariant`) directly via `Temporal.safety_inductive`
   without trusting BFS or ROBBD exploration.
2. **Anti-Softlock Well-Founded Ranking (`checkNoSoftlockCert`, `checkNoSoftlockCert_sound`)**:
   proves `NoSoftlock` directly via strong induction on `rank : Fin n → Nat`, rejecting
   any cyclic fake ranking witness.
3. **Exact Rational MDP / DTMC SIVI Bellman Certificates (`checkMdpMaxUpper`, `checkMdpMaxLower`,
   `checkMdpMinUpper`, `checkMdpMinLower`, `checkMdpSiviCert`)**:
   - Upper bounds (`P_max ≤ hi`, `P_min ≤ hi`) proved sound for all finite horizons `k` by
     Park induction (`checkMdpMaxUpper_sound`, `checkMdpMinUpper_sound`).
   - Lower bounds (`lo ≤ P_max`, `lo ≤ P_min`) proved sound against every super-harmonic
     vector via a minimum-rank maximum principle (`checkMdpMaxLower_sound`,
     `checkMdpMinLower_sound`), defeating fake `lo = 1` witnesses on cycles and MECs.
4. **Exact Rational Forward Absorption Mass-Flow Certificates (`checkForwardCert`,
   `checkForwardCert_sound`)**:
   proves the exact telescopic occupation-measure identity
   `acc(k) + ∑_s μ_rem(s) · p_k*(s) = α_abs(k) + ∑_s α(s) · p_k*(s)`,
   establishing `acc(k) ≤ P_true(k) ≤ acc(k) + rem` and total mass conservation
   `∑_k acc(k) + rem ≤ 1` with zero floating-point trust.

All checkers run in `O(n + E)` time on sparse adjacency / edge lists.
-/

namespace JaquayMetatheory.Cert

open JaquayMetatheory.Temporal
open JaquayMetatheory.Oracle

/-! ## 1. Exact Rational Algebra & Order (`ExactRat`) -/

namespace RatAlg

def Le (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def Lt (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

def Eqv (a b : ExactRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def neg (a : ExactRat) : ExactRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : ExactRat) : ExactRat :=
  ExactRat.add a (neg b)

def ltBool (a b : ExactRat) : Bool :=
  decide (a.num * (b.den : Int) < b.num * (a.den : Int))

def nonnegBool (a : ExactRat) : Bool :=
  ExactRat.le ExactRat.zero a

def posBool (a : ExactRat) : Bool :=
  ltBool ExactRat.zero a

theorem denPosInt (a : ExactRat) : (0 : Int) < (a.den : Int) := by
  have h := a.den_pos
  omega

theorem le_iff_prop (a b : ExactRat) : a.le b = true ↔ Le a b :=
  ExactRat.le_iff a b

theorem eqv_iff_prop (a b : ExactRat) : a.eqv b = true ↔ Eqv a b :=
  ExactRat.eqv_iff a b

theorem ltBool_iff (a b : ExactRat) : ltBool a b = true ↔ Lt a b := by
  simp [ltBool, Lt]

theorem nonnegBool_iff (a : ExactRat) : nonnegBool a = true ↔ Le ExactRat.zero a :=
  ExactRat.le_iff ExactRat.zero a

theorem posBool_iff (a : ExactRat) : posBool a = true ↔ Lt ExactRat.zero a :=
  ltBool_iff ExactRat.zero a

theorem zero_le_iff (a : ExactRat) : Le ExactRat.zero a ↔ 0 ≤ a.num := by
  simp [Le, ExactRat.zero]

theorem zero_lt_iff (a : ExactRat) : Lt ExactRat.zero a ↔ 0 < a.num := by
  simp [Lt, ExactRat.zero]

theorem le_one_iff (a : ExactRat) : Le a ExactRat.one ↔ a.num ≤ (a.den : Int) := by
  simp [Le, ExactRat.one]

theorem inUnit_iff_le (a : ExactRat) :
    a.inUnit = true ↔ (Le ExactRat.zero a ∧ Le a ExactRat.one) := by
  rw [ExactRat.inUnit_iff, zero_le_iff, le_one_iff]

theorem reduce_eqv (num : Int) (den : Nat) (h : 0 < den) :
    (ExactRat.reduce num den h).num * (den : Int) =
      num * ((ExactRat.reduce num den h).den : Int) := by
  unfold ExactRat.reduce
  dsimp only
  split
  · rename_i hg
    let g := Nat.gcd num.natAbs den
    have hgd1 : (g : Int) ∣ num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left num.natAbs den)
    have hgd2 : g ∣ den := Nat.gcd_dvd_right num.natAbs den
    have hnum : (num / (g : Int)) * (g : Int) = num := Int.ediv_mul_cancel hgd1
    have hden_nat : g * (den / g) = den := Nat.mul_div_cancel' hgd2
    have hden : (g : Int) * ((den / g : Nat) : Int) = (den : Int) := by
      rw [← Int.natCast_mul, hden_nat]
    show (num / (g : Int)) * (den : Int) = num * ((den / g : Nat) : Int)
    calc
      (num / (g : Int)) * (den : Int)
          = (num / (g : Int)) * ((g : Int) * ((den / g : Nat) : Int)) := by rw [hden]
      _ = ((num / (g : Int)) * (g : Int)) * ((den / g : Nat) : Int) := by rw [Int.mul_assoc]
      _ = num * ((den / g : Nat) : Int) := by rw [hnum]
  · rfl

theorem eqv_refl (a : ExactRat) : Eqv a a := rfl

theorem eqv_symm {a b : ExactRat} (h : Eqv a b) : Eqv b a := h.symm

theorem eqv_trans {a b c : ExactRat} (h1 : Eqv a b) (h2 : Eqv b c) : Eqv a c := by
  have hb : (b.den : Int) ≠ 0 := Int.ne_of_gt (denPosInt b)
  apply Int.eq_of_mul_eq_mul_right hb
  calc
    a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
    _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]

theorem le_refl (a : ExactRat) : Le a a := Int.le_refl _

theorem le_of_eqv {a b : ExactRat} (h : Eqv a b) : Le a b := Int.le_of_eq h

theorem le_of_lt {a b : ExactRat} (h : Lt a b) : Le a b := Int.le_of_lt h

theorem not_lt_self (a : ExactRat) : ¬ Lt a a := Int.lt_irrefl _

theorem le_trans {a b c : ExactRat} (h1 : Le a b) (h2 : Le b c) : Le a c := by
  have hb : (0 : Int) < (b.den : Int) := denPosInt b
  have ha : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (denPosInt a)
  have hc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (denPosInt c)
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 hc
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 ha
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_right_comm]
  have hcomb : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1'
      _ = b.num * (c.den : Int) * (a.den : Int) := hmid
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2'
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.le_of_mul_le_mul_right hcomb hb

theorem lt_of_lt_of_le {a b c : ExactRat} (h1 : Lt a b) (h2 : Le b c) : Lt a c := by
  have hb : (0 : Int) < (b.den : Int) := denPosInt b
  have ha : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (denPosInt a)
  have hc : (0 : Int) < (c.den : Int) := denPosInt c
  have h1' : a.num * (b.den : Int) * (c.den : Int) < b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right h1 hc
  have h2' : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 ha
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ < b.num * (a.den : Int) * (c.den : Int) := h1'
      _ = b.num * (c.den : Int) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ c.num * (b.den : Int) * (a.den : Int) := h2'
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hb)

theorem lt_of_le_of_lt {a b c : ExactRat} (h1 : Le a b) (h2 : Lt b c) : Lt a c := by
  have hb : (0 : Int) < (b.den : Int) := denPosInt b
  have ha : (0 : Int) < (a.den : Int) := denPosInt a
  have hc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (denPosInt c)
  have h1' : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 hc
  have h2' : b.num * (c.den : Int) * (a.den : Int) < c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 ha
  have hcomb : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = a.num * (b.den : Int) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ ≤ b.num * (a.den : Int) * (c.den : Int) := h1'
      _ = b.num * (c.den : Int) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ < c.num * (b.den : Int) * (a.den : Int) := h2'
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hb)

theorem le_total (a b : ExactRat) : Le a b ∨ Le b a := Int.le_total _ _

theorem le_or_lt (a b : ExactRat) : Le a b ∨ Lt b a := by
  unfold Le Lt
  by_cases h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)
  · exact Or.inl h
  · exact Or.inr (by omega)

theorem add_raw (a b : ExactRat) :
    Eqv (ExactRat.add a b) ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ :=
  reduce_eqv _ _ _

theorem mul_raw (a b : ExactRat) :
    Eqv (ExactRat.mul a b) ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩ :=
  reduce_eqv _ _ _

theorem add_congr {a1 a2 b1 b2 : ExactRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (ExactRat.add a1 b1) (ExactRat.add a2 b2) := by
  refine eqv_trans (add_raw a1 b1) (eqv_trans ?_ (eqv_symm (add_raw a2 b2)))
  show (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) =
       (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (b1.den : Int) (a2.den : Int)]
    have hr : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (b2.den : Int) (a1.den : Int), Int.mul_comm (b2.den : Int) (b1.den : Int)]
    rw [hl, hr, ha]
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    have hl : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (a1.den : Int) (a2.den : Int), Int.mul_comm (a1.den : Int) (b2.den : Int),
          Int.mul_left_comm (a2.den : Int) (b2.den : Int), Int.mul_comm (a2.den : Int) (a1.den : Int)]
    have hr : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (a2.den : Int) (a1.den : Int), Int.mul_comm (a2.den : Int) (b1.den : Int),
          Int.mul_left_comm (a1.den : Int) (b1.den : Int)]
    rw [hl, hr, hb]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem mul_congr {a1 a2 b1 b2 : ExactRat} (ha : Eqv a1 a2) (hb : Eqv b1 b2) :
    Eqv (ExactRat.mul a1 b1) (ExactRat.mul a2 b2) := by
  refine eqv_trans (mul_raw a1 b1) (eqv_trans ?_ (eqv_symm (mul_raw a2 b2)))
  show (a1.num * b1.num) * ((a2.den * b2.den : Nat) : Int) =
       (a2.num * b2.num) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul]
  calc
    a1.num * b1.num * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * (b1.num * (b2.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1.num, ← Int.mul_assoc]
    _ = (a2.num * (a1.den : Int)) * (b2.num * (b1.den : Int)) := by rw [ha, hb]
    _ = a2.num * b2.num * ((a1.den : Int) * (b1.den : Int)) := by
          rw [Int.mul_assoc, Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]

theorem add_comm (a b : ExactRat) : Eqv (ExactRat.add a b) (ExactRat.add b a) := by
  refine eqv_trans (add_raw a b) (eqv_trans ?_ (eqv_symm (add_raw b a)))
  show (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
       (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.add_comm (a.num * (b.den : Int)), Nat.mul_comm b.den a.den]

theorem add_assoc (a b c : ExactRat) :
    Eqv (ExactRat.add (ExactRat.add a b) c) (ExactRat.add a (ExactRat.add b c)) := by
  have hab := add_raw a b
  have hbc := add_raw b c
  refine eqv_trans (add_congr hab (eqv_refl c)) ?_
  refine eqv_trans ?_ (add_congr (eqv_refl a) (eqv_symm hbc))
  refine eqv_trans (add_raw _ c) (eqv_trans ?_ (eqv_symm (add_raw a _)))
  show ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den * b.den : Nat) : Int)) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * ((b.den * c.den : Nat) : Int) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
        (((a.den * b.den) * c.den : Nat) : Int)
  have hden : a.den * (b.den * c.den) = (a.den * b.den) * c.den := (Nat.mul_assoc _ _ _).symm
  rw [hden]
  apply congrArg (· * (((a.den * b.den) * c.den : Nat) : Int))
  simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
  have h1 : (a.den : Int) * (c.den : Int) = (c.den : Int) * (a.den : Int) := Int.mul_comm _ _
  have h2 : (a.den : Int) * (b.den : Int) = (b.den : Int) * (a.den : Int) := Int.mul_comm _ _
  rw [h1, h2]

theorem add_zero (a : ExactRat) : Eqv (ExactRat.add a ExactRat.zero) a := by
  refine eqv_trans (add_raw a ExactRat.zero) ?_
  show (a.num * (1 : Int) + 0 * (a.den : Int)) * (a.den : Int) =
       a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem zero_add (a : ExactRat) : Eqv (ExactRat.add ExactRat.zero a) a :=
  eqv_trans (add_comm ExactRat.zero a) (add_zero a)

theorem mul_comm (a b : ExactRat) : Eqv (ExactRat.mul a b) (ExactRat.mul b a) := by
  refine eqv_trans (mul_raw a b) (eqv_trans ?_ (eqv_symm (mul_raw b a)))
  show (a.num * b.num) * ((b.den * a.den : Nat) : Int) =
       (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]

theorem mul_assoc (a b c : ExactRat) :
    Eqv (ExactRat.mul (ExactRat.mul a b) c) (ExactRat.mul a (ExactRat.mul b c)) := by
  refine eqv_trans (mul_congr (mul_raw a b) (eqv_refl c)) ?_
  refine eqv_trans ?_ (mul_congr (eqv_refl a) (eqv_symm (mul_raw b c)))
  refine eqv_trans (mul_raw _ c) (eqv_trans ?_ (eqv_symm (mul_raw a _)))
  show (a.num * b.num * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
       (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc a.den b.den c.den]

theorem mul_one (a : ExactRat) : Eqv (ExactRat.mul a ExactRat.one) a := by
  refine eqv_trans (mul_raw a ExactRat.one) ?_
  show (a.num * 1) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp

theorem one_mul (a : ExactRat) : Eqv (ExactRat.mul ExactRat.one a) a :=
  eqv_trans (mul_comm ExactRat.one a) (mul_one a)

theorem mul_zero (a : ExactRat) : Eqv (ExactRat.mul a ExactRat.zero) ExactRat.zero := by
  refine eqv_trans (mul_raw a ExactRat.zero) ?_
  show (a.num * 0) * (1 : Int) = 0 * ((a.den * 1 : Nat) : Int)
  simp

theorem zero_mul (a : ExactRat) : Eqv (ExactRat.mul ExactRat.zero a) ExactRat.zero :=
  eqv_trans (mul_comm ExactRat.zero a) (mul_zero a)

theorem mul_add (a b c : ExactRat) :
    Eqv (ExactRat.mul a (ExactRat.add b c))
        (ExactRat.add (ExactRat.mul a b) (ExactRat.mul a c)) := by
  refine eqv_trans (mul_congr (eqv_refl a) (add_raw b c)) ?_
  refine eqv_trans (mul_raw a _) ?_
  refine eqv_trans ?_ (add_congr (eqv_symm (mul_raw a b)) (eqv_symm (mul_raw a c)))
  refine eqv_trans ?_ (eqv_symm (add_raw _ _))
  show (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) *
        (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
       (a.num * b.num * ((a.den * c.den : Nat) : Int) +
        a.num * c.num * ((a.den * b.den : Nat) : Int)) *
        ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
  have h1 :
      a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc]
    -- Both sides are a.num * b.num * {a.den, a.den, b.den, c.den, c.den}
    have hL : (c.den : Int) * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * (c.den : Int)))) =
              (a.den : Int) * ((c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))) := by
      rw [Int.mul_left_comm (c.den : Int) (a.den : Int)]
      rw [Int.mul_left_comm (c.den : Int) (b.den : Int)]
      rw [Int.mul_left_comm (b.den : Int) (c.den : Int)]
      rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
    rw [hL]
  have h2 :
      a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    simp only [Int.mul_assoc]
    have hL : (b.den : Int) * ((a.den : Int) * ((b.den : Int) * ((a.den : Int) * (c.den : Int)))) =
              (a.den : Int) * ((b.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int)))) := by
      rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
      congr 1; congr 1
      rw [Int.mul_left_comm (b.den : Int) (a.den : Int)]
    rw [hL]
  rw [h1, h2]

theorem add_mul (a b c : ExactRat) :
    Eqv (ExactRat.mul (ExactRat.add a b) c)
        (ExactRat.add (ExactRat.mul a c) (ExactRat.mul b c)) := by
  refine eqv_trans (mul_comm (ExactRat.add a b) c) ?_
  refine eqv_trans (mul_add c a b) ?_
  exact add_congr (mul_comm c a) (mul_comm c b)

theorem sub_add_cancel (a b : ExactRat) :
    Eqv (ExactRat.add (sub a b) b) a := by
  unfold sub neg
  refine eqv_trans (add_assoc a ⟨-b.num, b.den, b.den_pos⟩ b) ?_
  have h0 : Eqv (ExactRat.add ⟨-b.num, b.den, b.den_pos⟩ b) ExactRat.zero := by
    refine eqv_trans (add_raw _ b) ?_
    show (-b.num * (b.den : Int) + b.num * (b.den : Int)) * 1 = 0 * ((b.den * b.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  exact eqv_trans (add_congr (eqv_refl a) h0) (add_zero a)

theorem add_le_add {a1 a2 b1 b2 : ExactRat} (ha : Le a1 a2) (hb : Le b1 b2) :
    Le (ExactRat.add a1 b1) (ExactRat.add a2 b2) := by
  refine le_trans (le_of_eqv (add_raw a1 b1)) (le_trans ?_ (le_of_eqv (eqv_symm (add_raw a2 b2))))
  show (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) ≤
       (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have hbd : (0 : Int) ≤ (b1.den : Int) * (b2.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (denPosInt b1)) (Int.le_of_lt (denPosInt b2))
  have had : (0 : Int) ≤ (a1.den : Int) * (a2.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (denPosInt a1)) (Int.le_of_lt (denPosInt a2))
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) ≤
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    have h := Int.mul_le_mul_of_nonneg_right ha hbd
    have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (b1.den : Int) (a2.den : Int)]
    have hr : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (b2.den : Int) (a1.den : Int)]
      rw [Int.mul_comm (b2.den : Int) (b1.den : Int)]
    rw [hl, hr]; exact h
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) ≤
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    have h := Int.mul_le_mul_of_nonneg_right hb had
    have hl : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (a1.den : Int) (a2.den : Int)]
      rw [Int.mul_comm (a1.den : Int) (b2.den : Int)]
      rw [Int.mul_left_comm (a2.den : Int) (b2.den : Int)]
      rw [Int.mul_comm (a2.den : Int) (a1.den : Int)]
    have hr : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (a2.den : Int) (a1.den : Int)]
      rw [Int.mul_comm (a2.den : Int) (b1.den : Int)]
      rw [Int.mul_left_comm (a1.den : Int) (b1.den : Int)]
    rw [hl, hr]; exact h
  exact Int.add_le_add h1 h2

theorem add_lt_add_of_lt_of_le {a1 a2 b1 b2 : ExactRat} (ha : Lt a1 a2) (hb : Le b1 b2) :
    Lt (ExactRat.add a1 b1) (ExactRat.add a2 b2) := by
  refine lt_of_le_of_lt (le_of_eqv (add_raw a1 b1))
    (lt_of_lt_of_le ?_ (le_of_eqv (eqv_symm (add_raw a2 b2))))
  show (a1.num * (b1.den : Int) + b1.num * (a1.den : Int)) * ((a2.den * b2.den : Nat) : Int) <
       (a2.num * (b2.den : Int) + b2.num * (a2.den : Int)) * ((a1.den * b1.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have hbd : (0 : Int) < (b1.den : Int) * (b2.den : Int) :=
    Int.mul_pos (denPosInt b1) (denPosInt b2)
  have had : (0 : Int) ≤ (a1.den : Int) * (a2.den : Int) :=
    Int.mul_nonneg (Int.le_of_lt (denPosInt a1)) (Int.le_of_lt (denPosInt a2))
  have h1 : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) <
            a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    have h := Int.mul_lt_mul_of_pos_right ha hbd
    have hl : a1.num * (b1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              a1.num * (a2.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (b1.den : Int) (a2.den : Int)]
    have hr : a2.num * (b2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              a2.num * (a1.den : Int) * ((b1.den : Int) * (b2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (b2.den : Int) (a1.den : Int)]
      rw [Int.mul_comm (b2.den : Int) (b1.den : Int)]
    rw [hl, hr]; exact h
  have h2 : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) ≤
            b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) := by
    have h := Int.mul_le_mul_of_nonneg_right hb had
    have hl : b1.num * (a1.den : Int) * ((a2.den : Int) * (b2.den : Int)) =
              b1.num * (b2.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (a1.den : Int) (a2.den : Int)]
      rw [Int.mul_comm (a1.den : Int) (b2.den : Int)]
      rw [Int.mul_left_comm (a2.den : Int) (b2.den : Int)]
      rw [Int.mul_comm (a2.den : Int) (a1.den : Int)]
    have hr : b2.num * (a2.den : Int) * ((a1.den : Int) * (b1.den : Int)) =
              b2.num * (b1.den : Int) * ((a1.den : Int) * (a2.den : Int)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm (a2.den : Int) (a1.den : Int)]
      rw [Int.mul_comm (a2.den : Int) (b1.den : Int)]
      rw [Int.mul_left_comm (a1.den : Int) (b1.den : Int)]
    rw [hl, hr]; exact h
  exact Int.add_lt_add_of_lt_of_le h1 h2

theorem add_lt_add_of_le_of_lt {a1 a2 b1 b2 : ExactRat} (ha : Le a1 a2) (hb : Lt b1 b2) :
    Lt (ExactRat.add a1 b1) (ExactRat.add a2 b2) :=
  lt_of_le_of_lt (le_of_eqv (add_comm a1 b1))
    (lt_of_lt_of_le (add_lt_add_of_lt_of_le hb ha) (le_of_eqv (add_comm b2 a2)))

theorem mul_le_mul_of_nonneg_left {c a b : ExactRat} (hc : Le ExactRat.zero c) (hab : Le a b) :
    Le (ExactRat.mul c a) (ExactRat.mul c b) := by
  refine le_trans (le_of_eqv (mul_raw c a)) (le_trans ?_ (le_of_eqv (eqv_symm (mul_raw c b))))
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) ≤
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hcn : 0 ≤ c.num := (zero_le_iff c).mp hc
  have hcd : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (denPosInt c)
  have hfac : 0 ≤ c.num * (c.den : Int) := Int.mul_nonneg hcn hcd
  have h := Int.mul_le_mul_of_nonneg_left hab hfac
  have hl : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            c.num * (c.den : Int) * (a.num * (b.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm a.num (c.den : Int)]
  have hr : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            c.num * (c.den : Int) * (b.num * (a.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm b.num (c.den : Int)]
  rw [hl, hr]; exact h

theorem mul_le_mul_of_nonneg_right {c a b : ExactRat} (hc : Le ExactRat.zero c) (hab : Le a b) :
    Le (ExactRat.mul a c) (ExactRat.mul b c) :=
  le_trans (le_of_eqv (mul_comm a c))
    (le_trans (mul_le_mul_of_nonneg_left hc hab) (le_of_eqv (mul_comm c b)))

theorem mul_lt_mul_of_pos_left {c a b : ExactRat} (hc : Lt ExactRat.zero c) (hab : Lt a b) :
    Lt (ExactRat.mul c a) (ExactRat.mul c b) := by
  refine lt_of_le_of_lt (le_of_eqv (mul_raw c a))
    (lt_of_lt_of_le ?_ (le_of_eqv (eqv_symm (mul_raw c b))))
  show (c.num * a.num) * ((c.den * b.den : Nat) : Int) <
       (c.num * b.num) * ((c.den * a.den : Nat) : Int)
  simp only [Int.natCast_mul]
  have hcn : 0 < c.num := (zero_lt_iff c).mp hc
  have hfac : 0 < c.num * (c.den : Int) := Int.mul_pos hcn (denPosInt c)
  have h := Int.mul_lt_mul_of_pos_left hab hfac
  have hl : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
            c.num * (c.den : Int) * (a.num * (b.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm a.num (c.den : Int)]
  have hr : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
            c.num * (c.den : Int) * (b.num * (a.den : Int)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm b.num (c.den : Int)]
  rw [hl, hr]; exact h

theorem sub_le_sub {a1 a2 b1 b2 : ExactRat} (ha : Le a1 a2) (hb : Le b2 b1) :
    Le (sub a1 b1) (sub a2 b2) := by
  unfold sub
  apply add_le_add ha
  show (-b1.num) * (b2.den : Int) ≤ (-b2.num) * (b1.den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_le_neg hb

theorem le_iff_sub_nonneg (a b : ExactRat) : Le a b ↔ Le ExactRat.zero (sub b a) := by
  constructor
  · intro h
    have h0 : Eqv (sub a a) ExactRat.zero := by
      unfold sub neg
      refine eqv_trans (add_raw a _) ?_
      show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * 1 = 0 * ((a.den * a.den : Nat) : Int)
      rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
    exact le_trans (le_of_eqv (eqv_symm h0)) (sub_le_sub h (le_refl a))
  · intro h
    have h1 := add_le_add h (le_refl a)
    exact le_trans (le_of_eqv (eqv_symm (zero_add a)))
      (le_trans h1 (le_of_eqv (sub_add_cancel b a)))

theorem sub_add_eq (a b c : ExactRat) :
    Eqv (sub (ExactRat.add a b) c) (ExactRat.add a (sub b c)) :=
  add_assoc a b (neg c)

theorem mul_sub (a b c : ExactRat) :
    Eqv (ExactRat.mul a (sub b c))
        (sub (ExactRat.mul a b) (ExactRat.mul a c)) := by
  unfold sub
  refine eqv_trans (mul_add a b (neg c)) ?_
  apply add_congr (eqv_refl _)
  refine eqv_trans (mul_raw a (neg c)) ?_
  have hraw := mul_raw a c
  show (a.num * -c.num) * ((ExactRat.mul a c).den : Int) =
       (-(ExactRat.mul a c).num) * ((a.den * c.den : Nat) : Int)
  rw [Int.mul_neg, Int.neg_mul, Int.neg_mul]
  exact congrArg (- ·) hraw.symm

theorem sub_mul (a b c : ExactRat) :
    Eqv (ExactRat.mul (sub a b) c)
        (sub (ExactRat.mul a c) (ExactRat.mul b c)) := by
  refine eqv_trans (mul_comm (sub a b) c) ?_
  refine eqv_trans (mul_sub c a b) ?_
  unfold sub
  have hc1 := mul_comm c a
  have hc2 := mul_comm c b
  apply add_congr hc1
  show (-(ExactRat.mul c b).num) * ((ExactRat.mul b c).den : Int) =
       (-(ExactRat.mul b c).num) * ((ExactRat.mul c b).den : Int)
  rw [Int.neg_mul, Int.neg_mul]
  exact congrArg (- ·) hc2

theorem sumList_map_add {α : Type} (xs : List α) (f g : α → ExactRat) :
    Eqv (ExactRat.sumList (xs.map (fun x => ExactRat.add (f x) (g x))))
        (ExactRat.add (ExactRat.sumList (xs.map f)) (ExactRat.sumList (xs.map g))) := by
  induction xs with
  | nil => exact eqv_symm (add_zero ExactRat.zero)
  | cons x xs ih =>
    simp only [List.map_cons, ExactRat.sumList]
    refine eqv_trans (add_congr (eqv_refl _) ih) ?_
    refine eqv_trans (eqv_symm (add_assoc _ _ _)) ?_
    refine eqv_trans (add_congr (add_assoc (f x) (g x) _) (eqv_refl _)) ?_
    refine eqv_trans (add_congr (add_congr (eqv_refl _) (add_comm (g x) _)) (eqv_refl _)) ?_
    refine eqv_trans (add_congr (eqv_symm (add_assoc (f x) _ (g x))) (eqv_refl _)) ?_
    exact add_assoc _ (g x) _

theorem sumList_map_sub {α : Type} (xs : List α) (f g : α → ExactRat) :
    Eqv (ExactRat.sumList (xs.map (fun x => sub (f x) (g x))))
        (sub (ExactRat.sumList (xs.map f)) (ExactRat.sumList (xs.map g))) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, ExactRat.sumList]
    unfold sub neg
    exact eqv_symm (add_zero ExactRat.zero)
  | cons x xs ih =>
    simp only [List.map_cons, ExactRat.sumList]
    refine eqv_trans (add_congr (eqv_refl _) ih) ?_
    -- (fx - gx) + (sf - sg) = (fx + sf) - (gx + sg)
    have hneg_add : ∀ u v : ExactRat, Eqv (neg (ExactRat.add u v)) (ExactRat.add (neg u) (neg v)) := by
      intro u v
      have hraw := add_raw u v
      refine eqv_trans ?_ (eqv_symm (add_raw (neg u) (neg v)))
      show (-(ExactRat.add u v).num) * ((u.den * v.den : Nat) : Int) =
           ((-u.num) * (v.den : Int) + (-v.num) * (u.den : Int)) * ((ExactRat.add u v).den : Int)
      rw [Int.neg_mul, hraw]
      rw [Int.neg_mul, Int.neg_mul, ← Int.neg_add, Int.neg_mul]
    unfold sub
    refine eqv_trans ?_ (add_congr (eqv_refl _) (eqv_symm (hneg_add _ _)))
    refine eqv_trans (eqv_symm (add_assoc _ _ _)) ?_
    refine eqv_trans (add_congr (add_assoc (f x) (neg (g x)) _) (eqv_refl _)) ?_
    refine eqv_trans (add_congr (add_congr (eqv_refl _) (add_comm (neg (g x)) _)) (eqv_refl _)) ?_
    refine eqv_trans (add_congr (eqv_symm (add_assoc (f x) _ (neg (g x)))) (eqv_refl _)) ?_
    exact add_assoc _ (neg (g x)) _

theorem sumList_map_mul_left {α : Type} (xs : List α) (c : ExactRat) (f : α → ExactRat) :
    Eqv (ExactRat.sumList (xs.map (fun x => ExactRat.mul c (f x))))
        (ExactRat.mul c (ExactRat.sumList (xs.map f))) := by
  induction xs with
  | nil => exact eqv_symm (mul_zero c)
  | cons x xs ih =>
    simp only [List.map_cons, ExactRat.sumList]
    exact eqv_trans (add_congr (eqv_refl _) ih) (eqv_symm (mul_add c _ _))

theorem sumList_map_mul_right {α : Type} (xs : List α) (f : α → ExactRat) (c : ExactRat) :
    Eqv (ExactRat.sumList (xs.map (fun x => ExactRat.mul (f x) c)))
        (ExactRat.mul (ExactRat.sumList (xs.map f)) c) := by
  induction xs with
  | nil => exact eqv_symm (zero_mul c)
  | cons x xs ih =>
    simp only [List.map_cons, ExactRat.sumList]
    exact eqv_trans (add_congr (eqv_refl _) ih) (eqv_symm (add_mul _ _ c))

theorem sumList_map_zero {α : Type} (xs : List α) :
    Eqv (ExactRat.sumList (xs.map (fun _ => ExactRat.zero))) ExactRat.zero := by
  induction xs with
  | nil => exact eqv_refl _
  | cons _ xs ih =>
    simp only [List.map_cons, ExactRat.sumList]
    exact eqv_trans (zero_add _) ih

theorem sumList_le_sumList {α : Type} (xs : List α) (f g : α → ExactRat)
    (h : ∀ x ∈ xs, Le (f x) (g x)) :
    Le (ExactRat.sumList (xs.map f)) (ExactRat.sumList (xs.map g)) := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, ExactRat.sumList]
    exact add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumList_lt_sumList {α : Type} (xs : List α) (f g : α → ExactRat)
    (hle : ∀ x ∈ xs, Le (f x) (g x))
    (hlt : ∃ x ∈ xs, Lt (f x) (g x)) :
    Lt (ExactRat.sumList (xs.map f)) (ExactRat.sumList (xs.map g)) := by
  induction xs with
  | nil => rcases hlt with ⟨_, hm, _⟩; cases hm
  | cons x xs ih =>
    simp only [List.map_cons, ExactRat.sumList]
    rcases hlt with ⟨y, hy, hylt⟩
    cases List.mem_cons.mp hy with
    | inl heq =>
      subst heq
      exact add_lt_add_of_lt_of_le hylt
        (sumList_le_sumList xs f g (fun z hz => hle z (List.mem_cons_of_mem _ hz)))
    | inr hmem =>
      exact add_lt_add_of_le_of_lt (hle x (List.mem_cons_self ..))
        (ih (fun z hz => hle z (List.mem_cons_of_mem _ hz)) ⟨y, hmem, hylt⟩)

theorem sumList_congr {α : Type} (xs : List α) (f g : α → ExactRat)
    (h : ∀ x ∈ xs, Eqv (f x) (g x)) :
    Eqv (ExactRat.sumList (xs.map f)) (ExactRat.sumList (xs.map g)) := by
  induction xs with
  | nil => exact eqv_refl _
  | cons x xs ih =>
    simp only [List.map_cons, ExactRat.sumList]
    exact add_congr (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sumList_nonneg {α : Type} (xs : List α) (f : α → ExactRat)
    (h : ∀ x ∈ xs, Le ExactRat.zero (f x)) :
    Le ExactRat.zero (ExactRat.sumList (xs.map f)) :=
  le_trans (le_of_eqv (eqv_symm (sumList_map_zero xs))) (sumList_le_sumList xs (fun _ => ExactRat.zero) f h)

/-- Sum over `Fin n`. -/
def sumFin (n : Nat) (f : Fin n → ExactRat) : ExactRat :=
  ExactRat.sumList ((List.finRange n).map f)

theorem sumFin_le {n : Nat} (f g : Fin n → ExactRat) (h : ∀ i, Le (f i) (g i)) :
    Le (sumFin n f) (sumFin n g) :=
  sumList_le_sumList (List.finRange n) f g (fun i _ => h i)

theorem sumFin_congr {n : Nat} (f g : Fin n → ExactRat) (h : ∀ i, Eqv (f i) (g i)) :
    Eqv (sumFin n f) (sumFin n g) :=
  sumList_congr (List.finRange n) f g (fun i _ => h i)

theorem sumFin_add {n : Nat} (f g : Fin n → ExactRat) :
    Eqv (sumFin n (fun i => ExactRat.add (f i) (g i)))
        (ExactRat.add (sumFin n f) (sumFin n g)) :=
  sumList_map_add (List.finRange n) f g

theorem sumFin_sub {n : Nat} (f g : Fin n → ExactRat) :
    Eqv (sumFin n (fun i => sub (f i) (g i)))
        (sub (sumFin n f) (sumFin n g)) :=
  sumList_map_sub (List.finRange n) f g

theorem sumFin_nonneg {n : Nat} (f : Fin n → ExactRat) (h : ∀ i, Le ExactRat.zero (f i)) :
    Le ExactRat.zero (sumFin n f) :=
  sumList_nonneg (List.finRange n) f (fun i _ => h i)

theorem sumFin_zero (n : Nat) : Eqv (sumFin n (fun _ => ExactRat.zero)) ExactRat.zero :=
  sumList_map_zero (List.finRange n)

/-- Pointwise single-index delta update preserves sum + delta. -/
theorem sumList_delta {α : Type} [DecidableEq α] (xs : List α) (hnd : xs.Nodup)
    (f : α → ExactRat) (target : α) (delta : ExactRat) :
    Eqv (ExactRat.sumList (xs.map (fun x => if x = target then ExactRat.add (f x) delta else f x)))
        (if target ∈ xs then ExactRat.add (ExactRat.sumList (xs.map f)) delta
         else ExactRat.sumList (xs.map f)) := by
  induction xs with
  | nil => simp [ExactRat.sumList, eqv_refl]
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_xs⟩
    simp only [List.map_cons, ExactRat.sumList]
    by_cases hx : x = target
    · subst hx
      have hmem : x ∈ x :: xs := List.mem_cons_self ..
      simp only [↓reduceIte, hmem]
      have ih0 := ih hnd_xs
      simp only [hnotmem, ↓reduceIte] at ih0
      refine eqv_trans (add_congr (eqv_refl _) ih0) ?_
      refine eqv_trans (add_assoc (f x) delta _) ?_
      refine eqv_trans (add_congr (eqv_refl _) (add_comm delta _)) ?_
      exact eqv_symm (add_assoc (f x) _ delta)
    · have hmem_iff : (target ∈ x :: xs) ↔ (target ∈ xs) := by
        simp [List.mem_cons, Ne.symm hx]
      simp only [hx, ↓reduceIte, hmem_iff]
      have ih0 := ih hnd_xs
      by_cases htm : target ∈ xs
      · simp only [htm, ↓reduceIte] at ih0 ⊢
        refine eqv_trans (add_congr (eqv_refl _) ih0) ?_
        exact eqv_symm (add_assoc (f x) _ delta)
      · simp only [htm, ↓reduceIte] at ih0 ⊢
        exact add_congr (eqv_refl _) ih0

theorem sumFin_delta {n : Nat} (f : Fin n → ExactRat) (target : Fin n) (delta : ExactRat) :
    Eqv (sumFin n (fun i => if i = target then ExactRat.add (f i) delta else f i))
        (ExactRat.add (sumFin n f) delta) := by
  have h := sumList_delta (List.finRange n) (List.nodup_finRange n) f target delta
  have hmem : target ∈ List.finRange n := List.mem_finRange target
  simpa [sumFin, hmem] using h

end RatAlg

open RatAlg

/-! ## 2. Sparse Finite Graph & Inductive Safety / Refutation Certificates (C1) -/

/-- Sparse finite transition system on `Fin n` with explicit adjacency lists for `O(n + E)` checking. -/
structure FinGraph (n : Nat) where
  init : Fin n → Bool
  adj : Fin n → List (Fin n)

def FinGraph.toTS {n : Nat} (g : FinGraph n) : TransitionSystem (Fin n) where
  init s := g.init s = true
  step s t := t ∈ g.adj s

/-- Checks that `I` is an inductive invariant on `g` (`init ⊆ I` and step-closed). -/
def checkInductive {n : Nat} (g : FinGraph n) (I : Fin n → Bool) : Bool :=
  finAll n (fun s => !g.init s || I s) &&
    finAll n (fun s => !I s || (g.adj s).all (fun t => I t))

theorem checkInductive_sound {n : Nat} (g : FinGraph n) (I : Fin n → Bool)
    (h : checkInductive g I = true) :
    SafetyInvariant g.toTS (fun s => I s = true) := by
  simp only [checkInductive, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true] at h
  rcases h with ⟨hInit, hStep⟩
  apply safety_inductive g.toTS (fun s => I s = true)
  · intro s hs
    rcases hInit s with hni | hi
    · rw [show g.init s = true from hs] at hni; cases hni
    · exact hi
  · intro s t hi hst
    rcases hStep s with hni | hall
    · rw [hi] at hni; cases hni
    · exact hall t hst

/-- C1: Inductive safety certificate checker (`O(n + E)`): verifies `I` is inductive and `I ⊆ P`. -/
def checkSafetyCert {n : Nat} (g : FinGraph n) (P I : Fin n → Bool) : Bool :=
  checkInductive g I &&
    finAll n (fun s => !I s || P s)

/-- C1 Soundness: any accepted `SafetyCert` proves `SafetyInvariant g.toTS P` without trusting BFS/ROBBD. -/
theorem checkSafetyCert_sound {n : Nat} (g : FinGraph n) (P I : Fin n → Bool)
    (h : checkSafetyCert g P I = true) :
    SafetyInvariant g.toTS (fun s => P s = true) := by
  simp only [checkSafetyCert, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h with ⟨hInd, hImp⟩
  have hReachI := checkInductive_sound g I hInd
  intro s hReach
  have hi := hReachI s hReach
  rcases hImp s with hni | hp
  · rw [hi] at hni; cases hni
  · exact hp

/-- Checks a finite step chain `s0 → s1 → ... → sk` ending in a `¬P` state. -/
def checkTraceChain {n : Nat} (g : FinGraph n) : Fin n → List (Fin n) → Bool
  | _, [] => true
  | u, v :: rest => decide (v ∈ g.adj u) && checkTraceChain g v rest

def traceLast {α : Type} : α → List α → α
  | u, [] => u
  | _, v :: rest => traceLast v rest

theorem checkTraceChain_reachable {n : Nat} (g : FinGraph n) :
    ∀ (u : Fin n) (rest : List (Fin n)),
      Reachable g.toTS u →
      checkTraceChain g u rest = true →
      Reachable g.toTS (traceLast u rest)
  | u, [], hr, _ => hr
  | u, v :: rest, hr, hc => by
    simp only [checkTraceChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact checkTraceChain_reachable g v rest (Reachable.step hr hc.1) hc.2

/-- C1 Refutation: validates a finite counterexample trace refuting `SafetyInvariant g.toTS P`. -/
def checkSafetyRefutationCert {n : Nat} (g : FinGraph n) (P : Fin n → Bool)
    (trace : List (Fin n)) : Bool :=
  match trace with
  | [] => false
  | s0 :: rest =>
    g.init s0 && checkTraceChain g s0 rest && !P (traceLast s0 rest)

theorem checkSafetyRefutationCert_sound {n : Nat} (g : FinGraph n) (P : Fin n → Bool)
    (trace : List (Fin n))
    (h : checkSafetyRefutationCert g P trace = true) :
    ¬ SafetyInvariant g.toTS (fun s => P s = true) := by
  cases trace with
  | nil => simp [checkSafetyRefutationCert] at h
  | cons s0 rest =>
    simp only [checkSafetyRefutationCert, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hInit, hChain⟩, hNotP⟩
    have hReach := checkTraceChain_reachable g s0 rest (Reachable.init hInit) hChain
    intro hInv
    have hp : P (traceLast s0 rest) = true := hInv (traceLast s0 rest) hReach
    rw [hNotP] at hp
    cases hp

/-! ## 3. Anti-Softlock Well-Founded Ranking Certificate (C2) -/

/-- C2: Anti-softlock ranking certificate checker (`O(n + E)`):
    1. `I` is inductive on `g`.
    2. Every `s ∈ I` with `¬Ended s` lies in the winning region `W`.
    3. Every `s ∈ W` either satisfies `Goal s` or has a successor `t ∈ g.adj s`
       with `W t = true` and strictly smaller `rank t < rank s`. -/
def checkNoSoftlockCert {n : Nat} (g : FinGraph n)
    (Ended Goal I W : Fin n → Bool) (rank : Fin n → Nat) : Bool :=
  checkInductive g I &&
    finAll n (fun s => !(I s && !Ended s) || W s) &&
    finAll n (fun s => !W s || Goal s || (g.adj s).any (fun t => W t && decide (rank t < rank s)))

/-- C2 Soundness: well-founded strong induction on `rank` proves `NoSoftlock g.toTS Ended Goal`. -/
theorem checkNoSoftlockCert_sound {n : Nat} (g : FinGraph n)
    (Ended Goal I W : Fin n → Bool) (rank : Fin n → Nat)
    (h : checkNoSoftlockCert g Ended Goal I W rank = true) :
    NoSoftlock g.toTS (fun s => Ended s = true) (fun s => Goal s = true) := by
  simp only [checkNoSoftlockCert, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hInd, hSub⟩, hRank⟩
  have hReachI := checkInductive_sound g I hInd
  have hWinReach : ∀ k (s : Fin n), rank s = k → W s = true → CanReach g.toTS (fun x => Goal x = true) s := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro s hks hWs
      rcases hRank s with (hNotW | hGoal) | ⟨t, hEdge, hWt, hLt⟩
      · rw [hWs] at hNotW; cases hNotW
      · exact CanReach.here hGoal
      · rw [hks] at hLt
        exact CanReach.step hEdge (ih (rank t) hLt t rfl hWt)
  intro s hReach hNotEnd
  have hIs := hReachI s hReach
  have hEndFalse : Ended s = false := by
    cases he : Ended s with
    | false => rfl
    | true => exact False.elim (hNotEnd he)
  have hWs : W s = true := by
    rcases hSub s with hneg | hw
    · simp [hIs, hEndFalse] at hneg
    · exact hw
  exact hWinReach (rank s) s rfl hWs

/-- C2 Refutation (`O(n + E)`): finite trace to a reachable non-ended `bad` state inside a
    step-closed `Trap` region disjoint from `Goal`, proving `¬ NoSoftlock` without trusting BFS. -/
def checkNoSoftlockRefutationCert {n : Nat} (g : FinGraph n)
    (Ended Goal Trap : Fin n → Bool) (trace : List (Fin n)) : Bool :=
  match trace with
  | [] => false
  | s0 :: rest =>
    let bad := traceLast s0 rest
    g.init s0 && checkTraceChain g s0 rest && !Ended bad && Trap bad &&
      finAll n (fun s => !Trap s || (!Goal s && (g.adj s).all (fun t => Trap t)))

theorem checkNoSoftlockRefutationCert_sound {n : Nat} (g : FinGraph n)
    (Ended Goal Trap : Fin n → Bool) (trace : List (Fin n))
    (h : checkNoSoftlockRefutationCert g Ended Goal Trap trace = true) :
    ¬ NoSoftlock g.toTS (fun s => Ended s = true) (fun s => Goal s = true) := by
  cases trace with
  | nil => simp [checkNoSoftlockRefutationCert] at h
  | cons s0 rest =>
    simp only [checkNoSoftlockRefutationCert, Bool.and_eq_true, Bool.not_eq_true',
      finAll_eq_true, Bool.or_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨⟨⟨hInit, hChain⟩, hNotEnd⟩, hTrapBad⟩, hTrapClosed⟩
    have hReachBad := checkTraceChain_reachable g s0 rest (Reachable.init hInit) hChain
    have hNoEscape : ∀ s, CanReach g.toTS (fun x => Goal x = true) s → Trap s = true → False := by
      intro s hCan
      induction hCan with
      | @here x hx =>
        intro hTx
        rcases hTrapClosed x with hNotTx | ⟨hNotGx, _⟩
        · rw [hTx] at hNotTx; cases hNotTx
        · rw [hx] at hNotGx; cases hNotGx
      | @step x y hEdge _ ih =>
        intro hTx
        rcases hTrapClosed x with hNotTx | ⟨_, hAdj⟩
        · rw [hTx] at hNotTx; cases hNotTx
        · exact ih (hAdj y hEdge)
    intro hNS
    have hNotEndedProp : ¬ (Ended (traceLast s0 rest) = true) := by
      rw [hNotEnd]; intro hc; cases hc
    exact hNoEscape (traceLast s0 rest) (hNS (traceLast s0 rest) hReachBad hNotEndedProp) hTrapBad

/-! ## 3b. Deadlock-Freedom & Refutation Certificates (C5) -/

/-- Deadlock-freedom modulo `Unless`: every reachable non-`Unless` state has a successor. -/
def DeadlockFree {S : Type u} (ts : TransitionSystem S) (Unless : S → Prop) : Prop :=
  ∀ s, Reachable ts s → ¬ Unless s → ∃ t, ts.step s t

/-- C5: Inductive deadlock-freedom certificate (`O(n + E)`). -/
def checkDeadlockFreeCert {n : Nat} (g : FinGraph n) (Unless I : Fin n → Bool) : Bool :=
  checkInductive g I &&
    finAll n (fun s => !I s || Unless s || !(g.adj s).isEmpty)

theorem checkDeadlockFreeCert_sound {n : Nat} (g : FinGraph n) (Unless I : Fin n → Bool)
    (h : checkDeadlockFreeCert g Unless I = true) :
    DeadlockFree g.toTS (fun s => Unless s = true) := by
  simp only [checkDeadlockFreeCert, Bool.and_eq_true, finAll_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h with ⟨hInd, hLive⟩
  have hReachI := checkInductive_sound g I hInd
  intro s hReach hNotUnless
  have hIs := hReachI s hReach
  rcases hLive s with (hNotI | hUnl) | hNonEmpty
  · rw [hIs] at hNotI; cases hNotI
  · exact False.elim (hNotUnless hUnl)
  · cases hadj : g.adj s with
    | nil => rw [hadj] at hNonEmpty; simp at hNonEmpty
    | cons t _ =>
      refine ⟨t, ?_⟩
      show t ∈ g.adj s
      rw [hadj]
      exact List.mem_cons_self ..

/-- C5 Refutation (`O(n + E)`): finite trace to a reachable terminal non-`Unless` state. -/
def checkDeadlockFreeRefutationCert {n : Nat} (g : FinGraph n) (Unless : Fin n → Bool)
    (trace : List (Fin n)) : Bool :=
  match trace with
  | [] => false
  | s0 :: rest =>
    let last := traceLast s0 rest
    g.init s0 && checkTraceChain g s0 rest && !Unless last && (g.adj last).isEmpty

theorem checkDeadlockFreeRefutationCert_sound {n : Nat} (g : FinGraph n) (Unless : Fin n → Bool)
    (trace : List (Fin n))
    (h : checkDeadlockFreeRefutationCert g Unless trace = true) :
    ¬ DeadlockFree g.toTS (fun s => Unless s = true) := by
  cases trace with
  | nil => simp [checkDeadlockFreeRefutationCert] at h
  | cons s0 rest =>
    simp only [checkDeadlockFreeRefutationCert, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hInit, hChain⟩, hNotUnl⟩, hEmpty⟩
    have hReach := checkTraceChain_reachable g s0 rest (Reachable.init hInit) hChain
    intro hDF
    have hNotUnlProp : ¬ (Unless (traceLast s0 rest) = true) := by
      rw [hNotUnl]; intro hc; cases hc
    obtain ⟨t, ht⟩ := hDF (traceLast s0 rest) hReach hNotUnlProp
    have hNil : g.adj (traceLast s0 rest) = [] := List.isEmpty_iff.mp hEmpty
    show False
    simp only [FinGraph.toTS, hNil] at ht
    cases ht

/-! ## 4. Exact Rational MDP / DTMC SIVI Bellman Certificates (C3) -/

/-- Finite MDP on `Fin n` with exact rational transition distributions.
    A DTMC is the special case where every state has at most 1 action. -/
structure FinMdp (n : Nat) where
  init : List (Fin n)
  actions : Fin n → List (List (Fin n × ExactRat))

def actExp {n : Nat} (a : List (Fin n × ExactRat)) (v : Fin n → ExactRat) : ExactRat :=
  ExactRat.sumList (a.map (fun (t, p) => ExactRat.mul p (v t)))

/-- Checks that every action distribution is non-empty, has weights in `[0, 1]`, and sums to `1`. -/
def FinMdp.wellFormed {n : Nat} (m : FinMdp n) : Bool :=
  !m.init.isEmpty &&
    finAll n fun s =>
      (m.actions s).all fun a =>
        !a.isEmpty &&
          a.all (fun (_, p) => p.inUnit) &&
          (ExactRat.sumList (a.map Prod.snd)).eqv ExactRat.one

def ratMax (a b : ExactRat) : ExactRat :=
  if a.le b then b else a

def ratMin (a b : ExactRat) : ExactRat :=
  if a.le b then a else b

def listRatMax : ExactRat → List ExactRat → ExactRat
  | acc, [] => acc
  | acc, x :: xs => listRatMax (ratMax acc x) xs

def listRatMin : ExactRat → List ExactRat → ExactRat
  | acc, [] => acc
  | acc, x :: xs => listRatMin (ratMin acc x) xs

theorem le_ratMax_left (a b : ExactRat) : Le a (ratMax a b) := by
  unfold ratMax
  cases h : a.le b with
  | true => exact (le_iff_prop a b).mp h
  | false => exact le_refl a

theorem le_ratMax_right (a b : ExactRat) : Le b (ratMax a b) := by
  unfold ratMax
  cases h : a.le b with
  | true => exact le_refl b
  | false =>
    cases le_total a b with
    | inl hab => rw [(le_iff_prop a b).mpr hab] at h; cases h
    | inr hba => exact hba

theorem ratMax_le {a b c : ExactRat} (ha : Le a c) (hb : Le b c) : Le (ratMax a b) c := by
  unfold ratMax
  cases a.le b <;> assumption

theorem ratMin_le_left (a b : ExactRat) : Le (ratMin a b) a := by
  unfold ratMin
  cases h : a.le b with
  | true => exact le_refl a
  | false =>
    cases le_total a b with
    | inl hab => rw [(le_iff_prop a b).mpr hab] at h; cases h
    | inr hba => exact hba

theorem ratMin_le_right (a b : ExactRat) : Le (ratMin a b) b := by
  unfold ratMin
  cases h : a.le b with
  | true => exact (le_iff_prop a b).mp h
  | false => exact le_refl b

theorem listRatMax_le (acc : ExactRat) (xs : List ExactRat) (c : ExactRat)
    (hacc : Le acc c) (hxs : ∀ x ∈ xs, Le x c) :
    Le (listRatMax acc xs) c := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    exact ih (ratMax acc x) (ratMax_le hacc (hxs x (List.mem_cons_self ..)))
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem listRatMin_le_acc (acc : ExactRat) (xs : List ExactRat) :
    Le (listRatMin acc xs) acc := by
  induction xs generalizing acc with
  | nil => exact le_refl acc
  | cons x xs ih =>
    exact le_trans (ih (ratMin acc x)) (ratMin_le_left acc x)

theorem listRatMin_le_mem (acc : ExactRat) (xs : List ExactRat) (y : ExactRat) (hy : y ∈ xs) :
    Le (listRatMin acc xs) y := by
  induction xs generalizing acc with
  | nil => cases hy
  | cons x xs ih =>
    cases List.mem_cons.mp hy with
    | inl heq =>
      subst heq
      exact le_trans (listRatMin_le_acc (ratMin acc y) xs) (ratMin_le_right acc y)
    | inr hmem =>
      exact ih (ratMin acc x) hmem

/-- Exact rational Bellman-max operator `T_max`. -/
def bellmanMax {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (v : Fin n → ExactRat) (s : Fin n) : ExactRat :=
  if target s then ExactRat.one
  else match m.actions s with
    | [] => ExactRat.zero
    | a :: rest => listRatMax (actExp a v) (rest.map (fun act => actExp act v))

/-- Exact rational Bellman-min operator `T_min`. -/
def bellmanMin {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (v : Fin n → ExactRat) (s : Fin n) : ExactRat :=
  if target s then ExactRat.one
  else match m.actions s with
    | [] => ExactRat.zero
    | a :: rest => listRatMin (actExp a v) (rest.map (fun act => actExp act v))

/-- Finite-horizon `k`-step iteration from `0`. -/
def iterBellman {n : Nat} (op : (Fin n → ExactRat) → (Fin n → ExactRat)) :
    Nat → (Fin n → ExactRat)
  | 0 => fun _ => ExactRat.zero
  | k + 1 => op (iterBellman op k)

theorem actExp_mono {n : Nat} (a : List (Fin n × ExactRat))
    (hnonneg : ∀ e ∈ a, Le ExactRat.zero e.2)
    (u v : Fin n → ExactRat) (huv : ∀ s, Le (u s) (v s)) :
    Le (actExp a u) (actExp a v) := by
  unfold actExp
  apply sumList_le_sumList
  intro e he
  exact mul_le_mul_of_nonneg_left (hnonneg e he) (huv e.1)

/-! ### 4a. `P_max` Upper Bound (`checkMdpMaxUpper`) — Park Induction -/

def checkMdpMaxUpper {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (hi : Fin n → ExactRat) : Bool :=
  m.wellFormed &&
    finAll n fun s =>
      (hi s).inUnit &&
        if target s then (hi s).eqv ExactRat.one
        else (m.actions s).all (fun a => (actExp a hi).le (hi s))

theorem checkMdpMaxUpper_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (hi : Fin n → ExactRat) (h : checkMdpMaxUpper m target hi = true) :
    ∀ k s, Le (iterBellman (bellmanMax m target) k s) (hi s) := by
  simp only [checkMdpMaxUpper, FinMdp.wellFormed, Bool.and_eq_true, finAll_eq_true,
    List.all_eq_true] at h
  rcases h with ⟨⟨_, hWf⟩, hHi⟩
  intro k
  induction k with
  | zero =>
    intro s
    exact ((inUnit_iff_le (hi s)).mp (hHi s).1).1
  | succ k ih =>
    intro s
    unfold iterBellman bellmanMax
    cases ht : target s with
    | true =>
      have h1 := (hHi s).2
      simp only [ht, ↓reduceIte] at h1
      exact le_of_eqv (eqv_symm ((eqv_iff_prop _ _).mp h1))
    | false =>
      have hActs := (hHi s).2
      simp only [ht, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hActs
      cases ha : m.actions s with
      | nil => exact ((inUnit_iff_le (hi s)).mp (hHi s).1).1
      | cons a0 rest =>
        have hExpBound : ∀ a ∈ m.actions s, Le (actExp a (iterBellman (bellmanMax m target) k)) (hi s) := by
          intro a ham
          have hnn : ∀ e ∈ a, Le ExactRat.zero e.2 := by
            intro e he
            have hw := ((hWf s a ham).1).2 e he
            exact ((inUnit_iff_le e.2).mp hw).1
          have hstep := (le_iff_prop _ _).mp (hActs a ham)
          exact le_trans (actExp_mono a hnn _ _ ih) hstep
        apply listRatMax_le
        · exact hExpBound a0 (by rw [ha]; exact List.mem_cons_self ..)
        · intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨a, ham, rfl⟩
          exact hExpBound a (by rw [ha]; exact List.mem_cons_of_mem _ ham)

/-! ### 4b. Minimum-Rank Maximum Principle (Shared Core for `P_max` & `P_min` Lower Bounds) -/

/-- Finds a maximizer `s*` of `f : Fin n → ExactRat` on `Fin n` that minimizes `rank s*`
    among all maximizers (finite nonempty domain `n > 0`). -/
theorem exists_max_min_rank {n : Nat} (hn : 0 < n) (f : Fin n → ExactRat) (rank : Fin n → Nat) :
    ∃ s : Fin n,
      (∀ t : Fin n, Le (f t) (f s)) ∧
      (∀ t : Fin n, Eqv (f t) (f s) → rank s ≤ rank t) := by
  -- Induction on prefix `k + 1 ≤ n`
  have aux : ∀ k (hk : k < n),
      ∃ s : Fin n, s.1 ≤ k ∧
        (∀ t : Fin n, t.1 ≤ k → Le (f t) (f s)) ∧
        (∀ t : Fin n, t.1 ≤ k → Eqv (f t) (f s) → rank s ≤ rank t) := by
    intro k
    induction k with
    | zero =>
      intro h0
      refine ⟨⟨0, h0⟩, Nat.le_refl 0, ?_, ?_⟩
      · intro t ht
        have heq : t = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero ht)
        subst heq; exact le_refl _
      · intro t ht _
        have heq : t = ⟨0, h0⟩ := Fin.ext (Nat.eq_zero_of_le_zero ht)
        subst heq; exact Nat.le_refl _
    | succ k ih =>
      intro hk
      obtain ⟨s, hsle, hmax, hmin⟩ := ih (by omega)
      let c : Fin n := ⟨k + 1, hk⟩
      cases le_or_lt (f c) (f s) with
      | inr hgt =>
        -- f s < f c: c is strictly better than everything in 0..k
        refine ⟨c, Nat.le_refl _, ?_, ?_⟩
        · intro t ht
          by_cases htc : t.1 = k + 1
          · have : t = c := Fin.ext htc; subst this; exact le_refl _
          · exact le_of_lt (lt_of_le_of_lt (hmax t (by omega)) hgt)
        · intro t ht heq
          by_cases htc : t.1 = k + 1
          · have : t = c := Fin.ext htc; subst this; exact Nat.le_refl _
          · have hlt := lt_of_le_of_lt (hmax t (by omega)) hgt
            exact False.elim (not_lt_self (f c) (lt_of_le_of_lt (le_of_eqv (eqv_symm heq)) hlt))
      | inl hle =>
        cases le_or_lt (f s) (f c) with
        | inr hlt =>
          -- f c < f s: s remains unique best
          refine ⟨s, by omega, ?_, ?_⟩
          · intro t ht
            by_cases htc : t.1 = k + 1
            · have : t = c := Fin.ext htc; subst this; exact hle
            · exact hmax t (by omega)
          · intro t ht heq
            by_cases htc : t.1 = k + 1
            · have : t = c := Fin.ext htc; subst this
              exact False.elim (not_lt_self (f s) (lt_of_le_of_lt (le_of_eqv (eqv_symm heq)) hlt))
            · exact hmin t (by omega) heq
        | inl hge =>
          -- f c ≈ f s: break tie by smaller rank
          have heqCS : Eqv (f c) (f s) := Int.le_antisymm hle hge
          by_cases hr : rank c < rank s
          · refine ⟨c, Nat.le_refl _, ?_, ?_⟩
            · intro t ht
              by_cases htc : t.1 = k + 1
              · have : t = c := Fin.ext htc; subst this; exact le_refl _
              · exact le_trans (hmax t (by omega)) (le_of_eqv (eqv_symm heqCS))
            · intro t ht heqt
              by_cases htc : t.1 = k + 1
              · have : t = c := Fin.ext htc; subst this; exact Nat.le_refl _
              · have hsle' := hmin t (by omega) (eqv_trans heqt heqCS)
                omega
          · refine ⟨s, by omega, ?_, ?_⟩
            · intro t ht
              by_cases htc : t.1 = k + 1
              · have : t = c := Fin.ext htc; subst this; exact hle
              · exact hmax t (by omega)
            · intro t ht heqt
              by_cases htc : t.1 = k + 1
              · have : t = c := Fin.ext htc; subst this; omega
              · exact hmin t (by omega) heqt
  obtain ⟨s, _, hmax, hmin⟩ := aux (n - 1) (by omega)
  exact ⟨s, fun t => hmax t (by omega), fun t heq => hmin t (by omega) heq⟩

/-- Core Maximum-Principle Lemma:
    If `d(s) = lo(s) - x(s)` satisfies `d(s) ≤ 0` outside `U`, and at every `s ∈ U`
    there is a stochastic row `a` (`p ≥ 0`, `∑ p = 1`) such that `d(s) ≤ ∑ p·d(t)`
    and some `(t, p) ∈ a` has `p > 0` with either `d(t) ≤ 0` or `rank t < rank s`,
    then `∀ s, lo s ≤ x s`! -/
theorem max_principle_lower_le {n : Nat}
    (lo x : Fin n → ExactRat) (rank : Fin n → Nat)
    (hStep : ∀ s : Fin n,
      Le (lo s) (x s) ∨
      ∃ a : List (Fin n × ExactRat),
        (∀ e ∈ a, Le ExactRat.zero e.2) ∧
        Eqv (ExactRat.sumList (a.map Prod.snd)) ExactRat.one ∧
        Le (lo s) (actExp a lo) ∧
        Le (actExp a x) (x s) ∧
        ∃ e ∈ a, Lt ExactRat.zero e.2 ∧ (Le (lo e.1) (x e.1) ∨ rank e.1 < rank s)) :
    ∀ s : Fin n, Le (lo s) (x s) := by
  intro s0
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le s0.1) s0.2
  let d : Fin n → ExactRat := fun s => sub (lo s) (x s)
  obtain ⟨sStar, hMax, hMinRank⟩ := exists_max_min_rank hn d rank
  -- Show d(sStar) ≤ 0; then for all s, d(s) ≤ d(sStar) ≤ 0, hence lo(s) ≤ x(s).
  have hNonPos : Le (d sStar) ExactRat.zero := by
    apply Classical.byContradiction
    intro hNotLe
    have hPos : Lt ExactRat.zero (d sStar) := by
      cases le_or_lt (d sStar) ExactRat.zero with
      | inl hle => exact False.elim (hNotLe hle)
      | inr hlt => exact hlt
    cases hStep sStar with
    | inl hle =>
      have hd0 : Le (d sStar) ExactRat.zero := by
        have h0 := (le_iff_sub_nonneg (lo sStar) (x sStar)).mp hle
        -- 0 ≤ x - lo implies lo - x ≤ 0
        have hneg : Eqv (ExactRat.add (d sStar) (sub (x sStar) (lo sStar))) ExactRat.zero := by
          have h1 : Eqv (ExactRat.add (d sStar) (x sStar)) (lo sStar) := sub_add_cancel _ _
          refine eqv_trans (add_congr (eqv_refl _) (eqv_refl _)) ?_
          show Eqv (ExactRat.add (sub (lo sStar) (x sStar)) (sub (x sStar) (lo sStar))) ExactRat.zero
          unfold sub neg
          have hraw := add_congr (add_raw (lo sStar) ⟨-(x sStar).num, (x sStar).den, (x sStar).den_pos⟩)
                                 (add_raw (x sStar) ⟨-(lo sStar).num, (lo sStar).den, (lo sStar).den_pos⟩)
          refine eqv_trans hraw ?_
          refine eqv_trans (add_raw _ _) ?_
          show (((lo sStar).num * ((x sStar).den : Int) + -(x sStar).num * ((lo sStar).den : Int)) *
                (((x sStar).den * (lo sStar).den : Nat) : Int) +
                ((x sStar).num * ((lo sStar).den : Int) + -(lo sStar).num * ((x sStar).den : Int)) *
                (((lo sStar).den * (x sStar).den : Nat) : Int)) * 1 =
               0 * ((((lo sStar).den * (x sStar).den) * ((x sStar).den * (lo sStar).den) : Nat) : Int)
          rw [Nat.mul_comm (x sStar).den (lo sStar).den]
          rw [← Int.add_mul]
          have hz : ((lo sStar).num * ((x sStar).den : Int) + -(x sStar).num * ((lo sStar).den : Int)) +
                    ((x sStar).num * ((lo sStar).den : Int) + -(lo sStar).num * ((x sStar).den : Int)) = 0 := by
            rw [Int.neg_mul, Int.neg_mul]
            omega
          rw [hz, Int.zero_mul, Int.zero_mul, Int.zero_mul]
        have hadd := add_le_add (le_refl (d sStar)) h0
        exact le_trans (le_of_eqv (eqv_symm (add_zero (d sStar))))
          (le_trans hadd (le_of_eqv hneg))
      exact not_lt_self ExactRat.zero (lt_of_lt_of_le hPos hd0)
    | inr hEx =>
      rcases hEx with ⟨a, hPnn, hPsum, hLoStep, hXStep, eStar, heMem, hePos, heDrop⟩
      -- d(sStar) ≤ actExp a lo - actExp a x ≈ actExp a d
      have hdStep : Le (d sStar) (actExp a d) := by
        have hsub : Le (d sStar) (sub (actExp a lo) (actExp a x)) := sub_le_sub hLoStep hXStep
        have hact : Eqv (actExp a d) (sub (actExp a lo) (actExp a x)) := by
          unfold actExp
          refine eqv_trans (sumList_congr a _ (fun e => sub (ExactRat.mul e.2 (lo e.1)) (ExactRat.mul e.2 (x e.1)))
            (fun e _ => mul_sub e.2 (lo e.1) (x e.1))) ?_
          exact sumList_map_sub a (fun e => ExactRat.mul e.2 (lo e.1)) (fun e => ExactRat.mul e.2 (x e.1))
        exact le_trans hsub (le_of_eqv (eqv_symm hact))
      -- Every term e ∈ a has p * d(t) ≤ p * d(sStar)
      have hTermLe : ∀ e ∈ a, Le (ExactRat.mul e.2 (d e.1)) (ExactRat.mul e.2 (d sStar)) :=
        fun e he => mul_le_mul_of_nonneg_left (hPnn e he) (hMax e.1)
      -- At eStar, d(eStar.1) < d(sStar), so p * d(eStar.1) < p * d(sStar)
      have hDropLt : Lt (d eStar.1) (d sStar) := by
        cases heDrop with
        | inl hleE =>
          have hdE : Le (d eStar.1) ExactRat.zero := by
            have h0 := (le_iff_sub_nonneg (lo eStar.1) (x eStar.1)).mp hleE
            have hneg : Eqv (ExactRat.add (d eStar.1) (sub (x eStar.1) (lo eStar.1))) ExactRat.zero := by
              unfold d sub neg
              refine eqv_trans (add_congr (add_raw (lo eStar.1) ⟨-(x eStar.1).num, (x eStar.1).den, (x eStar.1).den_pos⟩)
                                          (add_raw (x eStar.1) ⟨-(lo eStar.1).num, (lo eStar.1).den, (lo eStar.1).den_pos⟩)) ?_
              refine eqv_trans (add_raw _ _) ?_
              show (((lo eStar.1).num * ((x eStar.1).den : Int) + -(x eStar.1).num * ((lo eStar.1).den : Int)) *
                    (((x eStar.1).den * (lo eStar.1).den : Nat) : Int) +
                    ((x eStar.1).num * ((lo eStar.1).den : Int) + -(lo eStar.1).num * ((x eStar.1).den : Int)) *
                    (((lo eStar.1).den * (x eStar.1).den : Nat) : Int)) * 1 =
                   0 * ((((lo eStar.1).den * (x eStar.1).den) * ((x eStar.1).den * (lo eStar.1).den) : Nat) : Int)
              rw [Nat.mul_comm (x eStar.1).den (lo eStar.1).den, ← Int.add_mul]
              have hz : ((lo eStar.1).num * ((x eStar.1).den : Int) + -(x eStar.1).num * ((lo eStar.1).den : Int)) +
                        ((x eStar.1).num * ((lo eStar.1).den : Int) + -(lo eStar.1).num * ((x eStar.1).den : Int)) = 0 := by
                rw [Int.neg_mul, Int.neg_mul]
                omega
              rw [hz, Int.zero_mul, Int.zero_mul, Int.zero_mul]
            exact le_trans (le_of_eqv (eqv_symm (add_zero (d eStar.1))))
              (le_trans (add_le_add (le_refl (d eStar.1)) h0) (le_of_eqv hneg))
          exact lt_of_le_of_lt hdE hPos
        | inr hRankLt =>
          cases le_or_lt (d sStar) (d eStar.1) with
          | inr hlt => exact hlt
          | inl hge =>
            have heq : Eqv (d eStar.1) (d sStar) := Int.le_antisymm (hMax eStar.1) hge
            have hleR := hMinRank eStar.1 heq
            omega
      have hTermLt : Lt (ExactRat.mul eStar.2 (d eStar.1)) (ExactRat.mul eStar.2 (d sStar)) :=
        mul_lt_mul_of_pos_left hePos hDropLt
      -- Strict sum inequality: actExp a d < (∑ p) * d(sStar) ≈ d(sStar)
      have hSumLt : Lt (actExp a d) (ExactRat.sumList (a.map (fun e => ExactRat.mul e.2 (d sStar)))) :=
        sumList_lt_sumList a (fun e => ExactRat.mul e.2 (d e.1))
          (fun e => ExactRat.mul e.2 (d sStar)) hTermLe ⟨eStar, heMem, hTermLt⟩
      have hRhsEq : Eqv (ExactRat.sumList (a.map (fun e => ExactRat.mul e.2 (d sStar)))) (d sStar) := by
        refine eqv_trans (sumList_map_mul_right a Prod.snd (d sStar)) ?_
        exact eqv_trans (mul_congr hPsum (eqv_refl _)) (one_mul (d sStar))
      exact not_lt_self (d sStar) (lt_of_le_of_lt hdStep (lt_of_lt_of_le hSumLt (le_of_eqv hRhsEq)))
  -- Now d(s0) ≤ d(sStar) ≤ 0, so lo(s0) ≤ x(s0)
  have hd0 : Le (d s0) ExactRat.zero := le_trans (hMax s0) hNonPos
  have hadd := add_le_add hd0 (le_refl (x s0))
  exact le_trans (le_of_eqv (eqv_symm (sub_add_cancel (lo s0) (x s0))))
    (le_trans hadd (le_of_eqv (zero_add (x s0))))

/-! ### 4c. `P_max` Lower Bound (`checkMdpMaxLower`) -/

/-- Witness-policy super-harmonic predicate: `x` is non-negative, `≥ 1` on `target`,
    and satisfies `actExp a x ≤ x s` for every non-target state with action `pol s`. -/
def IsPolicySuperHarmonic {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (pol : Fin n → Nat) (x : Fin n → ExactRat) : Prop :=
  (∀ s, Le ExactRat.zero (x s)) ∧
  (∀ s, target s = true → Le ExactRat.one (x s)) ∧
  (∀ s a, target s = false → (m.actions s)[pol s]? = some a → Le (actExp a x) (x s))

def checkMdpMaxLower {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat) : Bool :=
  m.wellFormed &&
    finAll n fun s =>
      (lo s).inUnit &&
        if target s then true
        else if !posBool (lo s) then true
        else
          match (m.actions s)[pol s]? with
          | none => false
          | some a =>
            (lo s).le (actExp a lo) &&
              a.any (fun (t, p) => posBool p && (target t || decide (rank t < rank s)))

/-- C3 (`P_max` Lower Bound Soundness):
    Any accepted `(lo, pol, rank)` proves `lo ≤ x` for EVERY super-harmonic vector `x`
    of policy `pol` (including `P^pol`, `P_max`, and any verified upper bound `hi`).
    Defeats fake `lo = 1` on cycles/MECs because `rank` strictly decreases along a positive-prob edge. -/
theorem checkMdpMaxLower_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (h : checkMdpMaxLower m target lo pol rank = true)
    (x : Fin n → ExactRat) (hx : IsPolicySuperHarmonic m target pol x) :
    ∀ s, Le (lo s) (x s) := by
  simp only [checkMdpMaxLower, FinMdp.wellFormed, Bool.and_eq_true, finAll_eq_true,
    List.all_eq_true] at h
  rcases h with ⟨⟨_, hWf⟩, hLo⟩
  rcases hx with ⟨hxNn, hxTgt, hxStep⟩
  apply max_principle_lower_le lo x rank
  intro s
  have hUnit := (inUnit_iff_le (lo s)).mp (hLo s).1
  cases ht : target s with
  | true => exact Or.inl (le_trans hUnit.2 (hxTgt s ht))
  | false =>
    cases hp : posBool (lo s) with
    | false =>
      have hlo0 : Le (lo s) ExactRat.zero := by
        cases le_or_lt (lo s) ExactRat.zero with
        | inl hle => exact hle
        | inr hgt =>
          rw [(posBool_iff (lo s)).mpr hgt] at hp; cases hp
      exact Or.inl (le_trans hlo0 (hxNn s))
    | true =>
      have hs := (hLo s).2
      simp only [ht, hp, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hs
      cases hget : (m.actions s)[pol s]? with
      | none => rw [hget] at hs; cases hs
      | some a =>
        rw [hget] at hs
        simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hs
        rcases hs with ⟨hLoAct, ⟨e, heMem, hePos, heDrop⟩⟩
        have ham : a ∈ m.actions s := List.mem_of_getElem? hget
        have hPnn : ∀ u ∈ a, Le ExactRat.zero u.2 := fun u hu =>
          ((inUnit_iff_le u.2).mp ((hWf s a ham).1.2 u hu)).1
        have hPsum : Eqv (ExactRat.sumList (a.map Prod.snd)) ExactRat.one :=
          (eqv_iff_prop _ _).mp (hWf s a ham).2
        refine Or.inr ⟨a, hPnn, hPsum, (le_iff_prop _ _).mp hLoAct, hxStep s a ht hget,
          e, heMem, (posBool_iff e.2).mp hePos, ?_⟩
        cases heDrop with
        | inl heTgt =>
          have hEu := (inUnit_iff_le (lo e.1)).mp (hLo e.1).1
          exact Or.inl (le_trans hEu.2 (hxTgt e.1 heTgt))
        | inr hRlt => exact Or.inr hRlt

theorem checkMdpMaxCert_lo_le_hi {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo hi : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (hLo : checkMdpMaxLower m target lo pol rank = true)
    (hHi : checkMdpMaxUpper m target hi = true) :
    ∀ s, Le (lo s) (hi s) := by
  apply checkMdpMaxLower_sound m target lo pol rank hLo hi
  simp only [checkMdpMaxUpper, Bool.and_eq_true, finAll_eq_true] at hHi
  rcases hHi with ⟨_, hH⟩
  refine ⟨fun s => ((inUnit_iff_le (hi s)).mp (hH s).1).1, ?_, ?_⟩
  · intro s ht
    have hs := (hH s).2
    simp only [ht, ↓reduceIte] at hs
    exact le_of_eqv (eqv_symm ((eqv_iff_prop _ _).mp hs))
  · intro s a ht hget
    have hs := (hH s).2
    simp only [ht, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hs
    exact (le_iff_prop _ _).mp (hs a (List.mem_of_getElem? hget))

/-! ### 4d. `P_min` Upper Bound (`checkMdpMinUpper`) & Lower Bound (`checkMdpMinLower`) -/

def checkMdpMinUpper {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (hi : Fin n → ExactRat) (pol : Fin n → Nat) : Bool :=
  m.wellFormed &&
    finAll n fun s =>
      (hi s).inUnit &&
        if target s then (hi s).eqv ExactRat.one
        else if (m.actions s).isEmpty then true
        else
          match (m.actions s)[pol s]? with
          | none => false
          | some a => (actExp a hi).le (hi s)

theorem checkMdpMinUpper_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (hi : Fin n → ExactRat) (pol : Fin n → Nat)
    (h : checkMdpMinUpper m target hi pol = true) :
    ∀ k s, Le (iterBellman (bellmanMin m target) k s) (hi s) := by
  simp only [checkMdpMinUpper, FinMdp.wellFormed, Bool.and_eq_true, finAll_eq_true,
    List.all_eq_true] at h
  rcases h with ⟨⟨_, hWf⟩, hHi⟩
  intro k
  induction k with
  | zero =>
    intro s
    exact ((inUnit_iff_le (hi s)).mp (hHi s).1).1
  | succ k ih =>
    intro s
    unfold iterBellman bellmanMin
    cases ht : target s with
    | true =>
      have hs := (hHi s).2
      simp only [ht, ↓reduceIte] at hs
      exact le_of_eqv (eqv_symm ((eqv_iff_prop _ _).mp hs))
    | false =>
      have hs := (hHi s).2
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hs
      cases ha : m.actions s with
      | nil => exact ((inUnit_iff_le (hi s)).mp (hHi s).1).1
      | cons a0 rest =>
        simp only [ha, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hs
        cases hget : (a0 :: rest)[pol s]? with
        | none => rw [hget] at hs; cases hs
        | some a =>
          rw [hget] at hs
          have ham_cons : a ∈ a0 :: rest := List.mem_of_getElem? hget
          have ham : a ∈ m.actions s := by rw [ha]; exact ham_cons
          have hnn : ∀ e ∈ a, Le ExactRat.zero e.2 := fun e he =>
            ((inUnit_iff_le e.2).mp ((hWf s a ham).1.2 e he)).1
          have hstep : Le (actExp a (iterBellman (bellmanMin m target) k)) (hi s) :=
            le_trans (actExp_mono a hnn _ _ ih) ((le_iff_prop _ _).mp hs)
          cases List.mem_cons.mp ham_cons with
          | inl heq =>
            subst heq
            exact le_trans (listRatMin_le_acc _ _) hstep
          | inr hmem =>
            have hin : actExp a (iterBellman (bellmanMin m target) k) ∈
                rest.map (fun act => actExp act (iterBellman (bellmanMin m target) k)) :=
              List.mem_map.mpr ⟨a, hmem, rfl⟩
            exact le_trans (listRatMin_le_mem _ _ _ hin) hstep

def checkMdpMinLower {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo : Fin n → ExactRat) (rank : Fin n → Nat) : Bool :=
  m.wellFormed &&
    finAll n fun s =>
      (lo s).inUnit &&
        if target s then true
        else if !posBool (lo s) then true
        else
          !(m.actions s).isEmpty &&
            (m.actions s).all fun a =>
              (lo s).le (actExp a lo) &&
                a.any (fun (t, p) => posBool p && (target t || decide (rank t < rank s)))

/-- C3 (`P_min` Lower Bound Soundness):
    For EVERY total policy `σ` (picking a valid action whenever `actions s ≠ []`) and EVERY
    super-harmonic vector `x` of `σ`, `∀ s, lo s ≤ x s`! -/
theorem checkMdpMinLower_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo : Fin n → ExactRat) (rank : Fin n → Nat)
    (h : checkMdpMinLower m target lo rank = true)
    (σ : Fin n → Nat)
    (hσ : ∀ s, (m.actions s).isEmpty = false → σ s < (m.actions s).length)
    (x : Fin n → ExactRat) (hx : IsPolicySuperHarmonic m target σ x) :
    ∀ s, Le (lo s) (x s) := by
  simp only [checkMdpMinLower, FinMdp.wellFormed, Bool.and_eq_true, finAll_eq_true,
    List.all_eq_true] at h
  rcases h with ⟨⟨_, hWf⟩, hLo⟩
  rcases hx with ⟨hxNn, hxTgt, hxStep⟩
  apply max_principle_lower_le lo x rank
  intro s
  have hUnit := (inUnit_iff_le (lo s)).mp (hLo s).1
  cases ht : target s with
  | true => exact Or.inl (le_trans hUnit.2 (hxTgt s ht))
  | false =>
    cases hp : posBool (lo s) with
    | false =>
      have hlo0 : Le (lo s) ExactRat.zero := by
        cases le_or_lt (lo s) ExactRat.zero with
        | inl hle => exact hle
        | inr hgt => rw [(posBool_iff (lo s)).mpr hgt] at hp; cases hp
      exact Or.inl (le_trans hlo0 (hxNn s))
    | true =>
      have hs := (hLo s).2
      simp only [ht, hp, Bool.false_eq_true, Bool.not_true, ↓reduceIte, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true] at hs
      rcases hs with ⟨hNonEmpty, hAllActs⟩
      have hltLen := hσ s hNonEmpty
      let a := (m.actions s)[σ s]'hltLen
      have hget : (m.actions s)[σ s]? = some a := List.getElem?_eq_getElem hltLen
      have ham : a ∈ m.actions s := List.getElem_mem hltLen
      have haOk := hAllActs a ham
      simp only [Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at haOk
      rcases haOk with ⟨hLoAct, ⟨e, heMem, hePos, heDrop⟩⟩
      have hPnn : ∀ u ∈ a, Le ExactRat.zero u.2 := fun u hu =>
        ((inUnit_iff_le u.2).mp ((hWf s a ham).1.2 u hu)).1
      have hPsum : Eqv (ExactRat.sumList (a.map Prod.snd)) ExactRat.one :=
        (eqv_iff_prop _ _).mp (hWf s a ham).2
      refine Or.inr ⟨a, hPnn, hPsum, (le_iff_prop _ _).mp hLoAct, hxStep s a ht hget,
        e, heMem, (posBool_iff e.2).mp hePos, ?_⟩
      cases heDrop with
      | inl heTgt =>
        have hEu := (inUnit_iff_le (lo e.1)).mp (hLo e.1).1
        exact Or.inl (le_trans hEu.2 (hxTgt e.1 heTgt))
      | inr hRlt => exact Or.inr hRlt

theorem checkMdpMinCert_lo_le_hi {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo hi : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (hLo : checkMdpMinLower m target lo rank = true)
    (hHi : checkMdpMinUpper m target hi pol = true) :
    ∀ s, Le (lo s) (hi s) := by
  simp only [checkMdpMinUpper, Bool.and_eq_true, finAll_eq_true] at hHi
  rcases hHi with ⟨_, hH⟩
  -- Build a total policy σ agreeing with `pol` on non-target states with actions
  let σ : Fin n → Nat := fun s =>
    if pol s < (m.actions s).length then pol s else 0
  apply checkMdpMinLower_sound m target lo rank hLo σ
  · intro s hne
    have hpos : 0 < (m.actions s).length := by
      cases ha : m.actions s with
      | nil => simp [ha] at hne
      | cons _ _ => simp
    dsimp only [σ]
    split
    · assumption
    · exact hpos
  · refine ⟨fun s => ((inUnit_iff_le (hi s)).mp (hH s).1).1, ?_, ?_⟩
    · intro s ht
      have hs := (hH s).2
      simp only [ht, ↓reduceIte] at hs
      exact le_of_eqv (eqv_symm ((eqv_iff_prop _ _).mp hs))
    · intro s a ht hget
      have hs := (hH s).2
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hs
      cases hne : (m.actions s).isEmpty with
      | true =>
        have hlen : (m.actions s).length = 0 := List.isEmpty_iff_length_eq_zero.mp hne
        have hlt : σ s < (m.actions s).length := by
          apply Classical.byContradiction
          intro hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
        omega
      | false =>
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hs
        cases hgp : (m.actions s)[pol s]? with
        | none => rw [hgp] at hs; cases hs
        | some a' =>
          have hplt : pol s < (m.actions s).length := by
            apply Classical.byContradiction
            intro hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hgp; cases hgp
          have hσeq : σ s = pol s := by simp [σ, hplt]
          rw [hσeq, hgp] at hget
          injection hget with haeq
          subst haeq
          rw [hgp] at hs
          exact (le_iff_prop _ _).mp hs

/-! ### 4e. Combined `MdpSiviCert` (with Exact Rational Threshold Check) -/

inductive MdpOptMode where
  | max
  | min
  deriving DecidableEq, Repr

inductive ThresholdOp where
  | ge
  | le
  deriving DecidableEq, Repr

/-- Exact rational threshold postcondition at all initial states `init`. -/
def ThresholdHolds {n : Nat} (init : List (Fin n)) (lo hi : Fin n → ExactRat)
    (threshold : Option (ThresholdOp × ExactRat)) : Prop :=
  match threshold with
  | none => True
  | some (.ge, thr) => ∀ r ∈ init, Le thr (lo r)
  | some (.le, thr) => ∀ r ∈ init, Le (hi r) thr

/-- Exact rational SIVI certificate check for `P_max` or `P_min` with optional exact threshold
    check against initial states (`init` non-empty). -/
def checkMdpSiviCert {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (mode : MdpOptMode) (lo hi : Fin n → ExactRat)
    (pol : Fin n → Nat) (rank : Fin n → Nat)
    (threshold : Option (ThresholdOp × ExactRat)) : Bool :=
  let boundsOk :=
    match mode with
    | .max => checkMdpMaxUpper m target hi && checkMdpMaxLower m target lo pol rank
    | .min => checkMdpMinUpper m target hi pol && checkMdpMinLower m target lo rank
  let threshOk :=
    match threshold with
    | none => true
    | some (.ge, thr) => m.init.all (fun r => thr.le (lo r))
    | some (.le, thr) => m.init.all (fun r => (hi r).le thr)
  boundsOk && threshOk

private theorem thresholdHolds_of_bool {n : Nat} (init : List (Fin n))
    (lo hi : Fin n → ExactRat) (threshold : Option (ThresholdOp × ExactRat))
    (h : (match threshold with
      | none => true
      | some (.ge, thr) => init.all (fun r => thr.le (lo r))
      | some (.le, thr) => init.all (fun r => (hi r).le thr)) = true) :
    ThresholdHolds init lo hi threshold := by
  cases threshold with
  | none => trivial
  | some p =>
    rcases p with ⟨op, thr⟩
    cases op with
    | ge =>
      simp only [List.all_eq_true] at h
      intro r hr
      exact (le_iff_prop thr (lo r)).mp (h r hr)
    | le =>
      simp only [List.all_eq_true] at h
      intro r hr
      exact (le_iff_prop (hi r) thr).mp (h r hr)

theorem checkMdpSiviCert_max_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo hi : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (threshold : Option (ThresholdOp × ExactRat))
    (h : checkMdpSiviCert m target .max lo hi pol rank threshold = true) :
    (∀ k s, Le (iterBellman (bellmanMax m target) k s) (hi s)) ∧
    (∀ x, IsPolicySuperHarmonic m target pol x → ∀ s, Le (lo s) (x s)) ∧
    (∀ s, Le (lo s) (hi s)) ∧
    ThresholdHolds m.init lo hi threshold := by
  simp only [checkMdpSiviCert, Bool.and_eq_true] at h
  rcases h with ⟨⟨hU, hL⟩, hT⟩
  exact ⟨checkMdpMaxUpper_sound m target hi hU,
         checkMdpMaxLower_sound m target lo pol rank hL,
         checkMdpMaxCert_lo_le_hi m target lo hi pol rank hL hU,
         thresholdHolds_of_bool m.init lo hi threshold hT⟩

theorem checkMdpSiviCert_max_threshold_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo hi : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (op : ThresholdOp) (thr : ExactRat)
    (h : checkMdpSiviCert m target .max lo hi pol rank (some (op, thr)) = true) :
    match op with
    | .ge => ∀ r ∈ m.init, ∀ x, IsPolicySuperHarmonic m target pol x → Le thr (x r)
    | .le => ∀ r ∈ m.init, ∀ k, Le (iterBellman (bellmanMax m target) k r) thr := by
  rcases checkMdpSiviCert_max_sound m target lo hi pol rank (some (op, thr)) h with
    ⟨hUpper, hLower, _, hThr⟩
  cases op with
  | ge =>
    intro r hr x hx
    exact le_trans (hThr r hr) (hLower x hx r)
  | le =>
    intro r hr k
    exact le_trans (hUpper k r) (hThr r hr)

theorem checkMdpSiviCert_min_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo hi : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (threshold : Option (ThresholdOp × ExactRat))
    (h : checkMdpSiviCert m target .min lo hi pol rank threshold = true) :
    (∀ k s, Le (iterBellman (bellmanMin m target) k s) (hi s)) ∧
    (∀ σ, (∀ s, (m.actions s).isEmpty = false → σ s < (m.actions s).length) →
      ∀ x, IsPolicySuperHarmonic m target σ x → ∀ s, Le (lo s) (x s)) ∧
    (∀ s, Le (lo s) (hi s)) ∧
    ThresholdHolds m.init lo hi threshold := by
  simp only [checkMdpSiviCert, Bool.and_eq_true] at h
  rcases h with ⟨⟨hU, hL⟩, hT⟩
  exact ⟨checkMdpMinUpper_sound m target hi pol hU,
         checkMdpMinLower_sound m target lo rank hL,
         checkMdpMinCert_lo_le_hi m target lo hi pol rank hL hU,
         thresholdHolds_of_bool m.init lo hi threshold hT⟩

theorem checkMdpSiviCert_min_threshold_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo hi : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (op : ThresholdOp) (thr : ExactRat)
    (h : checkMdpSiviCert m target .min lo hi pol rank (some (op, thr)) = true) :
    match op with
    | .ge => ∀ r ∈ m.init, ∀ σ,
        (∀ s, (m.actions s).isEmpty = false → σ s < (m.actions s).length) →
        ∀ x, IsPolicySuperHarmonic m target σ x → Le thr (x r)
    | .le => ∀ r ∈ m.init, ∀ k, Le (iterBellman (bellmanMin m target) k r) thr := by
  rcases checkMdpSiviCert_min_sound m target lo hi pol rank (some (op, thr)) h with
    ⟨hUpper, hLower, _, hThr⟩
  cases op with
  | ge =>
    intro r hr σ hσ x hx
    exact le_trans (hThr r hr) (hLower σ hσ x hx r)
  | le =>
    intro r hr k
    exact le_trans (hUpper k r) (hThr r hr)

/-- Exact rational SIVI threshold refutation checker: proves `P_opt` strictly violates `op thr`
    from at least one initial state `r ∈ m.init` (`hi r < thr` for `>=`, `thr < lo r` for `<=`). -/
def checkMdpSiviRefutationCert {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (mode : MdpOptMode) (lo hi : Fin n → ExactRat)
    (pol : Fin n → Nat) (rank : Fin n → Nat)
    (op : ThresholdOp) (thr : ExactRat) : Bool :=
  let boundsOk :=
    match mode with
    | .max => checkMdpMaxUpper m target hi && checkMdpMaxLower m target lo pol rank
    | .min => checkMdpMinUpper m target hi pol && checkMdpMinLower m target lo rank
  let refutedOk :=
    match op with
    | .ge => m.init.any (fun r => ltBool (hi r) thr)
    | .le => m.init.any (fun r => ltBool thr (lo r))
  boundsOk && refutedOk

theorem checkMdpSiviRefutationCert_max_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo hi : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (op : ThresholdOp) (thr : ExactRat)
    (h : checkMdpSiviRefutationCert m target .max lo hi pol rank op thr = true) :
    match op with
    | .ge => ∃ r ∈ m.init, ∀ k, Lt (iterBellman (bellmanMax m target) k r) thr
    | .le => ∃ r ∈ m.init, ∀ x, IsPolicySuperHarmonic m target pol x → Lt thr (x r) := by
  simp only [checkMdpSiviRefutationCert, Bool.and_eq_true] at h
  rcases h with ⟨⟨hU, hL⟩, hRef⟩
  have hUpper := checkMdpMaxUpper_sound m target hi hU
  have hLower := checkMdpMaxLower_sound m target lo pol rank hL
  cases op with
  | ge =>
    simp only [List.any_eq_true] at hRef
    rcases hRef with ⟨r, hr, hlt⟩
    exact ⟨r, hr, fun k => lt_of_le_of_lt (hUpper k r) ((ltBool_iff _ _).mp hlt)⟩
  | le =>
    simp only [List.any_eq_true] at hRef
    rcases hRef with ⟨r, hr, hlt⟩
    exact ⟨r, hr, fun x hx => lt_of_lt_of_le ((ltBool_iff _ _).mp hlt) (hLower x hx r)⟩

theorem checkMdpSiviRefutationCert_min_sound {n : Nat} (m : FinMdp n) (target : Fin n → Bool)
    (lo hi : Fin n → ExactRat) (pol : Fin n → Nat) (rank : Fin n → Nat)
    (op : ThresholdOp) (thr : ExactRat)
    (h : checkMdpSiviRefutationCert m target .min lo hi pol rank op thr = true) :
    match op with
    | .ge => ∃ r ∈ m.init, ∀ k, Lt (iterBellman (bellmanMin m target) k r) thr
    | .le => ∃ r ∈ m.init, ∀ σ,
        (∀ s, (m.actions s).isEmpty = false → σ s < (m.actions s).length) →
        ∀ x, IsPolicySuperHarmonic m target σ x → Lt thr (x r) := by
  simp only [checkMdpSiviRefutationCert, Bool.and_eq_true] at h
  rcases h with ⟨⟨hU, hL⟩, hRef⟩
  have hUpper := checkMdpMinUpper_sound m target hi pol hU
  have hLower := checkMdpMinLower_sound m target lo rank hL
  cases op with
  | ge =>
    simp only [List.any_eq_true] at hRef
    rcases hRef with ⟨r, hr, hlt⟩
    exact ⟨r, hr, fun k => lt_of_le_of_lt (hUpper k r) ((ltBool_iff _ _).mp hlt)⟩
  | le =>
    simp only [List.any_eq_true] at hRef
    rcases hRef with ⟨r, hr, hlt⟩
    exact ⟨r, hr, fun σ hσ x hx => lt_of_lt_of_le ((ltBool_iff _ _).mp hlt) (hLower σ hσ x hx r)⟩

/-! ## 4f. Deadlock-Stem Refutation for `P ~> Q` (C6) -/

/-- C6: Validates a deadlocked stem refuting `P ~> Q` under any fairness `F`:
    state `pIdx ≤ stem.length` satisfies `P`, and from `pIdx` through `endState` every state
    avoids `Q`, ending in deadlocked `endState`. -/
def checkDeadlockStemLeadsTo {n : Nat} (g : FinLTS n) (P Q : Fin n → Bool)
    (stem : List (Fin n × Nat)) (endState : Fin n) (pIdx : Nat) : Bool :=
  let firstState := match stem with
    | [] => endState
    | (s0, _) :: _ => s0
  g.init firstState &&
    checkEdgeChain g stem endState &&
    g.isDeadlocked endState &&
    decide (pIdx ≤ stem.length) &&
    P (chainState stem endState pIdx) &&
    !Q endState &&
    (stem.drop pIdx).all (fun (s, _) => !Q s)

theorem checkDeadlockStemLeadsTo_sound {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (P Q : Fin n → Bool) (stem : List (Fin n × Nat)) (endState : Fin n) (pIdx : Nat)
    (h : checkDeadlockStemLeadsTo g P Q stem endState pIdx = true) :
    ¬ LeadsToHolds g.toLTS (F.map FinFairClause.toClause)
        (fun s => P s = true) (fun s => Q s = true) := by
  simp only [checkDeadlockStemLeadsTo, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hInit, hChain⟩, hDead⟩, hPidxLe⟩, hP⟩, hNotEnd⟩, hDropNotQ⟩
  let D : DeadlockStem g.toLTS := {
    len := stem.length
    st := fun i => chainState stem endState i
    act := fun i => chainAct stem i
    init := by
      show g.init (chainState stem endState 0) = true
      cases stem with
      | nil => exact hInit
      | cons hd _ => exact hInit
    steps := fun i hi => checkEdgeChain_step g stem endState hChain i hi
    dead := by
      show Deadlocked g.toLTS (chainState stem endState stem.length)
      have hEnd : chainState stem endState stem.length = endState := by
        unfold chainState
        rw [List.getElem?_eq_none (Nat.le_refl _)]
      rw [hEnd]
      exact (g.isDeadlocked_iff endState).mp hDead
  }
  intro hLT
  have hPi : P (D.toRun.st pIdx) = true := by
    show P (chainState stem endState (min pIdx stem.length)) = true
    have hmin : min pIdx stem.length = pIdx := Nat.min_eq_left hPidxLe
    rw [hmin]
    exact hP
  obtain ⟨k, hpk, hqk⟩ := hLT D.toRun D.init (D.toRun_fair (F.map FinFairClause.toClause)) pIdx hPi
  let idx := min k stem.length
  have hqIdx : Q (chainState stem endState idx) = true := hqk
  by_cases hlt : idx < stem.length
  · have hpi : pIdx ≤ idx := by omega
    have hmem : stem[idx]'hlt ∈ stem.drop pIdx := by
      have hdrop : (stem.drop pIdx)[idx - pIdx]'(by simp; omega) = stem[idx]'hlt := by
        rw [List.getElem_drop]
        congr 1; omega
      rw [← hdrop]
      exact List.getElem_mem _
    have hcs : chainState stem endState idx = (stem[idx]'hlt).1 := by
      unfold chainState
      rw [List.getElem?_eq_getElem hlt]
    rw [hcs] at hqIdx
    have hf := hDropNotQ (stem[idx]'hlt) hmem
    rw [hqIdx] at hf
    cases hf
  · have heq : idx = stem.length := by omega
    have hEnd : chainState stem endState stem.length = endState := by
      unfold chainState
      rw [List.getElem?_eq_none (Nat.le_refl _)]
    rw [heq, hEnd] at hqIdx
    rw [hNotEnd] at hqIdx
    cases hqIdx

/-! ## 5. Exact Rational Forward Absorption Mass-Flow Certificate (C4) -/

/-- Sparse finite absorbing Markov chain (`n` transient states, `m` absorbing categories). -/
structure FinAbsorbingChain (n m : Nat) where
  alpha : Fin n → ExactRat
  alphaAbs : Fin m → ExactRat
  qEdges : Fin n → List (Fin n × ExactRat)
  rEdges : Fin n → List (Fin m × ExactRat)

/-- Sub-stochastic well-formedness: all initial masses and edge weights are non-negative,
    initial total mass ≤ 1, and every state's total outgoing probability ≤ 1. -/
def FinAbsorbingChain.wellFormed {n m : Nat} (c : FinAbsorbingChain n m) : Bool :=
  finAll n (fun s => nonnegBool (c.alpha s)) &&
    finAll m (fun k => nonnegBool (c.alphaAbs k)) &&
    (ExactRat.add (sumFin n c.alpha) (sumFin m c.alphaAbs)).le ExactRat.one &&
    finAll n fun s =>
      (c.qEdges s).all (fun (_, p) => nonnegBool p) &&
        (c.rEdges s).all (fun (_, p) => nonnegBool p) &&
        (ExactRat.add
          (ExactRat.sumList ((c.qEdges s).map Prod.snd))
          (ExactRat.sumList ((c.rEdges s).map Prod.snd))).le ExactRat.one

/-- Sparse bucket accumulation in `O(n + E)` using pure `Fin` array updates. -/
def addBucket {n : Nat} (arr : { a : Array ExactRat // a.size = n })
    (idx : Fin n) (delta : ExactRat) : { a : Array ExactRat // a.size = n } :=
  ⟨arr.1.set idx.1 (ExactRat.add (arr.1[idx.1]'(by omega)) delta) (by omega),
   by simp [arr.2]⟩

theorem addBucket_get {n : Nat} (arr : { a : Array ExactRat // a.size = n })
    (idx s : Fin n) (delta : ExactRat) :
    (addBucket arr idx delta).1[s.1]'(by rw [(addBucket arr idx delta).2]; exact s.2) =
      if s = idx then ExactRat.add (arr.1[s.1]'(by rw [arr.2]; exact s.2)) delta
      else arr.1[s.1]'(by rw [arr.2]; exact s.2) := by
  unfold addBucket
  by_cases h : s = idx
  · subst h
    simp [Array.getElem_set_self]
  · have hne : idx.1 ≠ s.1 := fun heq => h (Fin.ext heq.symm)
    simp only [h, ↓reduceIte]
    exact Array.getElem_set_ne _ _ hne

def zeroVec (n : Nat) : { a : Array ExactRat // a.size = n } :=
  ⟨Array.replicate n ExactRat.zero, Array.size_replicate⟩

def accumEdgeList {k : Nat} (acc : { a : Array ExactRat // a.size = k })
    (scale : ExactRat) : List (Fin k × ExactRat) → { a : Array ExactRat // a.size = k }
  | [] => acc
  | (t, p) :: rest => accumEdgeList (addBucket acc t (ExactRat.mul scale p)) scale rest

def computeBuckets {n k : Nat} (edges : Fin n → List (Fin k × ExactRat))
    (nu : Fin n → ExactRat) : { a : Array ExactRat // a.size = k } :=
  (List.finRange n).foldl (fun acc u => accumEdgeList acc (nu u) (edges u)) (zeroVec k)

def vecGet {n : Nat} (arr : { a : Array ExactRat // a.size = n }) (i : Fin n) : ExactRat :=
  arr.1[i.1]'(by rw [arr.2]; exact i.2)

/-- Fundamental linear-functional invariance of sparse bucket accumulation:
    `∑_i (accumEdgeList acc scale es)[i] * w(i) ≈ ∑_i acc[i] * w(i) + scale * ∑_{(t,p) ∈ es} p * w(t)`. -/
theorem sumFin_accumEdgeList {k : Nat} (acc : { a : Array ExactRat // a.size = k })
    (scale : ExactRat) (es : List (Fin k × ExactRat)) (w : Fin k → ExactRat) :
    Eqv (sumFin k (fun i => ExactRat.mul (vecGet (accumEdgeList acc scale es) i) (w i)))
        (ExactRat.add
          (sumFin k (fun i => ExactRat.mul (vecGet acc i) (w i)))
          (ExactRat.mul scale (ExactRat.sumList (es.map (fun (t, p) => ExactRat.mul p (w t)))))) := by
  induction es generalizing acc with
  | nil =>
    simp only [accumEdgeList, List.map_nil, ExactRat.sumList]
    exact eqv_symm (eqv_trans (add_congr (eqv_refl _) (mul_zero scale)) (add_zero _))
  | cons e rest ih =>
    rcases e with ⟨t, p⟩
    simp only [accumEdgeList, List.map_cons, ExactRat.sumList]
    refine eqv_trans (ih (addBucket acc t (ExactRat.mul scale p))) ?_
    -- Compute sumFin after single addBucket
    have hstep :
        Eqv (sumFin k (fun i => ExactRat.mul (vecGet (addBucket acc t (ExactRat.mul scale p)) i) (w i)))
            (ExactRat.add
              (sumFin k (fun i => ExactRat.mul (vecGet acc i) (w i)))
              (ExactRat.mul (ExactRat.mul scale p) (w t))) := by
      have hfn : ∀ i : Fin k,
          Eqv (ExactRat.mul (vecGet (addBucket acc t (ExactRat.mul scale p)) i) (w i))
              (if i = t then ExactRat.add (ExactRat.mul (vecGet acc i) (w i))
                              (ExactRat.mul (ExactRat.mul scale p) (w t))
               else ExactRat.mul (vecGet acc i) (w i)) := by
        intro i
        unfold vecGet
        rw [addBucket_get]
        by_cases hi : i = t
        · subst hi
          simp only [↓reduceIte]
          exact add_mul _ _ _
        · simp only [hi, ↓reduceIte]
          exact eqv_refl _
      exact eqv_trans (sumFin_congr _ _ hfn) (sumFin_delta _ t _)
    refine eqv_trans (add_congr hstep (eqv_refl _)) ?_
    refine eqv_trans (add_assoc _ _ _) ?_
    apply add_congr (eqv_refl _)
    refine eqv_trans (add_congr (mul_assoc scale p (w t)) (eqv_refl _)) ?_
    exact eqv_symm (mul_add scale _ _)

theorem sumFin_computeBuckets {n k : Nat} (edges : Fin n → List (Fin k × ExactRat))
    (nu : Fin n → ExactRat) (w : Fin k → ExactRat) :
    Eqv (sumFin k (fun i => ExactRat.mul (vecGet (computeBuckets edges nu) i) (w i)))
        (sumFin n (fun u => ExactRat.mul (nu u)
          (ExactRat.sumList ((edges u).map (fun (t, p) => ExactRat.mul p (w t)))))) := by
  -- Prove general foldl lemma over any list `us : List (Fin n)`
  have hfold : ∀ (us : List (Fin n)) (initAcc : { a : Array ExactRat // a.size = k }),
      Eqv (sumFin k (fun i => ExactRat.mul
            (vecGet (us.foldl (fun acc u => accumEdgeList acc (nu u) (edges u)) initAcc) i) (w i)))
          (ExactRat.add
            (sumFin k (fun i => ExactRat.mul (vecGet initAcc i) (w i)))
            (ExactRat.sumList (us.map (fun u => ExactRat.mul (nu u)
              (ExactRat.sumList ((edges u).map (fun (t, p) => ExactRat.mul p (w t)))))))) := by
    intro us
    induction us with
    | nil =>
      intro initAcc
      simp only [List.foldl_nil, List.map_nil, ExactRat.sumList]
      exact eqv_symm (add_zero _)
    | cons u rest ih =>
      intro initAcc
      simp only [List.foldl_cons, List.map_cons, ExactRat.sumList]
      refine eqv_trans (ih (accumEdgeList initAcc (nu u) (edges u))) ?_
      refine eqv_trans (add_congr (sumFin_accumEdgeList initAcc (nu u) (edges u) w) (eqv_refl _)) ?_
      exact add_assoc _ _ _
  have h0 : Eqv (sumFin k (fun i => ExactRat.mul (vecGet (zeroVec k) i) (w i))) ExactRat.zero := by
    refine eqv_trans (sumFin_congr _ (fun _ => ExactRat.zero) (fun i => ?_)) (sumFin_zero k)
    show Eqv (ExactRat.mul ((Array.replicate k ExactRat.zero)[i.1]'(by simp [i.2])) (w i)) ExactRat.zero
    rw [Array.getElem_replicate]
    exact zero_mul (w i)
  unfold computeBuckets sumFin
  exact eqv_trans (hfold (List.finRange n) (zeroVec k))
    (eqv_trans (add_congr h0 (eqv_refl _)) (zero_add _))

/-- Special case `w = indicator k`: extracts a single bucket's exact sum. -/
theorem vecGet_computeBuckets_eq {n m : Nat} (edges : Fin n → List (Fin m × ExactRat))
    (nu : Fin n → ExactRat) (k : Fin m) :
    Eqv (vecGet (computeBuckets edges nu) k)
        (sumFin n (fun u => ExactRat.mul (nu u)
          (ExactRat.sumList ((edges u).map (fun (k', r) => if k' = k then r else ExactRat.zero))))) := by
  let ind : Fin m → ExactRat := fun i => if i = k then ExactRat.one else ExactRat.zero
  have hL : Eqv (sumFin m (fun i => ExactRat.mul (vecGet (computeBuckets edges nu) i) (ind i)))
                (vecGet (computeBuckets edges nu) k) := by
    have hfn : ∀ i : Fin m,
        Eqv (ExactRat.mul (vecGet (computeBuckets edges nu) i) (ind i))
            (if i = k then ExactRat.add ExactRat.zero (vecGet (computeBuckets edges nu) k)
             else ExactRat.zero) := by
      intro i
      by_cases hi : i = k
      · subst hi
        simp only [ind, ↓reduceIte]
        exact eqv_trans (mul_one _) (eqv_symm (zero_add _))
      · simp only [ind, hi, ↓reduceIte]
        exact mul_zero _
    refine eqv_trans (sumFin_congr _ _ hfn) ?_
    refine eqv_trans (sumFin_delta (fun _ => ExactRat.zero) k (vecGet (computeBuckets edges nu) k)) ?_
    exact eqv_trans (add_congr (sumFin_zero m) (eqv_refl _)) (zero_add _)
  have hR := sumFin_computeBuckets edges nu ind
  refine eqv_trans (eqv_symm hL) (eqv_trans hR ?_)
  apply sumFin_congr
  intro u
  apply mul_congr (eqv_refl _)
  apply sumList_congr
  intro e _
  by_cases he : e.1 = k
  · simp only [ind, he, ↓reduceIte]; exact mul_one _
  · simp only [ind, he, ↓reduceIte]; exact mul_zero _

/-- Category `k` has zero direct absorption probability from all initial & transient states. -/
def catIsEmpty {n m : Nat} (c : FinAbsorbingChain n m) (k : Fin m) : Bool :=
  (c.alphaAbs k).eqv ExactRat.zero &&
    finAll n (fun u => (c.rEdges u).all (fun (k', r) => !(k' == k) || r.eqv ExactRat.zero))

/-- Exact absorption probability vector `pk` for category `k` satisfies the Bellman linear system:
    `0 ≤ pk(s) ≤ 1` and `pk(s) = R(s, k) + ∑_t Q(s, t) · pk(t)`. -/
def IsExactCatAbsorption {n m : Nat} (c : FinAbsorbingChain n m) (k : Fin m)
    (pk : Fin n → ExactRat) : Prop :=
  (∀ s, Le ExactRat.zero (pk s) ∧ Le (pk s) ExactRat.one) ∧
  (∀ s, Eqv (pk s)
    (ExactRat.add
      (ExactRat.sumList ((c.rEdges s).map (fun (k', r) => if k' = k then r else ExactRat.zero)))
      (ExactRat.sumList ((c.qEdges s).map (fun (t, q) => ExactRat.mul q (pk t))))))

/-- C4: Exact rational forward-absorption mass-flow certificate checker (`O(n + E)`).
    Verifies:
    1. Chain is well-formed (non-negative, sub-stochastic, initial mass ≤ 1).
    2. `nu ≥ 0` and exact sub-occupation flow balance `μ_rem(s) := α(s) + (ν Q)(s) - ν(s) ≥ 0`.
    3. `acc(k) = α_abs(k) + (ν R)(k)` for all categories `k`.
    4. `rem = ∑_s μ_rem(s)`.
    5. Claimed intervals `[claimLo k, claimHi k]` are enclosed (`claimLo k ≤ acc k`, and
       `claimHi k = 0` when category `k` is empty, otherwise `acc k + rem ≤ claimHi k`). -/
def checkForwardCert {n m : Nat} (c : FinAbsorbingChain n m)
    (nu : Fin n → ExactRat)
    (acc : Fin m → ExactRat) (rem : ExactRat)
    (claimLo claimHi : Fin m → ExactRat) : Bool :=
  if !c.wellFormed then false
  else
    let inQ := computeBuckets c.qEdges nu
    let accR := computeBuckets c.rEdges nu
    let muRem : Fin n → ExactRat := fun s => sub (ExactRat.add (c.alpha s) (vecGet inQ s)) (nu s)
    let nuOk := finAll n (fun s => nonnegBool (nu s) && nonnegBool (muRem s))
    let accOk := finAll m (fun k => (acc k).eqv (ExactRat.add (c.alphaAbs k) (vecGet accR k)))
    let remOk := rem.eqv (sumFin n muRem)
    let claimsOk := finAll m fun k =>
      (claimLo k).le (acc k) &&
        if catIsEmpty c k then (claimHi k).eqv ExactRat.zero
        else (ExactRat.add (acc k) rem).le (claimHi k)
    nuOk && accOk && remOk && claimsOk

/-- C4 Soundness: Any accepted `ForwardAbsorptionCert` proves:
    1. Exact conservation identity: `acc(k) + ∑_s μ_rem(s) · p_k*(s) = P_true(k)`,
    2. Sound lower bound: `claimLo(k) ≤ acc(k) ≤ P_true(k)`,
    3. Sound upper bound: `P_true(k) ≤ acc(k) + rem ≤ claimHi(k)` (for every non-empty category),
    4. Empty-category zero-inflation guard: `catIsEmpty c k → acc(k) = 0 ∧ claimHi(k) = 0`,
    5. Total mass conservation: `∑_k acc(k) + rem ≤ 1`. -/
theorem checkForwardCert_sound {n m : Nat} (c : FinAbsorbingChain n m)
    (nu : Fin n → ExactRat)
    (acc : Fin m → ExactRat) (rem : ExactRat)
    (claimLo claimHi : Fin m → ExactRat)
    (h : checkForwardCert c nu acc rem claimLo claimHi = true) :
    (∀ k pk, IsExactCatAbsorption c k pk →
      let pTrue := ExactRat.add (c.alphaAbs k) (sumFin n (fun s => ExactRat.mul (c.alpha s) (pk s)))
      Le (claimLo k) pTrue ∧
      Le (acc k) pTrue ∧
      Le pTrue (ExactRat.add (acc k) rem) ∧
      (catIsEmpty c k = false → Le pTrue (claimHi k))) ∧
    (∀ k, catIsEmpty c k = true → Eqv (acc k) ExactRat.zero ∧ Eqv (claimHi k) ExactRat.zero) ∧
    Le (ExactRat.add (sumFin m acc) rem) ExactRat.one := by
  unfold checkForwardCert at h
  cases hwf : c.wellFormed with
  | false => simp [hwf] at h
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      finAll_eq_true] at h
    rcases h with ⟨⟨⟨hNu, hAcc⟩, hRem⟩, hClaims⟩
    let inQ := computeBuckets c.qEdges nu
    let accR := computeBuckets c.rEdges nu
    let muRem : Fin n → ExactRat := fun s => sub (ExactRat.add (c.alpha s) (vecGet inQ s)) (nu s)
    have hMuNn : ∀ s, Le ExactRat.zero (muRem s) := fun s => (nonnegBool_iff _).mp (hNu s).2
    have hNuNn : ∀ s, Le ExactRat.zero (nu s) := fun s => (nonnegBool_iff _).mp (hNu s).1
    have hRemEq : Eqv rem (sumFin n muRem) := (eqv_iff_prop _ _).mp hRem
    -- Fundamental inner-product identity for any vector w : Fin n → ExactRat:
    -- ∑_s muRem(s)*w(s) + ∑_s nu(s)*w(s) ≈ ∑_s alpha(s)*w(s) + ∑_u nu(u)*(Q w)(u)
    have hBalance : ∀ w : Fin n → ExactRat,
        Eqv (ExactRat.add
              (sumFin n (fun s => ExactRat.mul (muRem s) (w s)))
              (sumFin n (fun s => ExactRat.mul (nu s) (w s))))
            (ExactRat.add
              (sumFin n (fun s => ExactRat.mul (c.alpha s) (w s)))
              (sumFin n (fun u => ExactRat.mul (nu u)
                (ExactRat.sumList ((c.qEdges u).map (fun (t, q) => ExactRat.mul q (w t))))))) := by
      intro w
      have hTerm : ∀ s : Fin n,
          Eqv (ExactRat.add (ExactRat.mul (muRem s) (w s)) (ExactRat.mul (nu s) (w s)))
              (ExactRat.add (ExactRat.mul (c.alpha s) (w s)) (ExactRat.mul (vecGet inQ s) (w s))) := by
        intro s
        refine eqv_trans (eqv_symm (add_mul (muRem s) (nu s) (w s))) ?_
        refine eqv_trans (mul_congr (sub_add_cancel _ _) (eqv_refl _)) ?_
        exact add_mul (c.alpha s) (vecGet inQ s) (w s)
      refine eqv_trans (eqv_symm (sumFin_add _ _)) ?_
      refine eqv_trans (sumFin_congr _ _ hTerm) ?_
      refine eqv_trans (sumFin_add _ _) ?_
      exact add_congr (eqv_refl _) (sumFin_computeBuckets c.qEdges nu w)
    refine ⟨?_, ?_, ?_⟩
    · -- Part 1: Category bounds
      intro k pk hPk
      rcases hPk with ⟨hPkUnit, hPkBell⟩
      let rK : Fin n → ExactRat := fun s =>
        ExactRat.sumList ((c.rEdges s).map (fun (k', r) => if k' = k then r else ExactRat.zero))
      let qPk : Fin n → ExactRat := fun s =>
        ExactRat.sumList ((c.qEdges s).map (fun (t, q) => ExactRat.mul q (pk t)))
      -- Expand ∑_s nu(s) * pk(s) = ∑_s nu(s) * rK(s) + ∑_s nu(s) * qPk(s)
      have hNuPk :
          Eqv (sumFin n (fun s => ExactRat.mul (nu s) (pk s)))
              (ExactRat.add
                (sumFin n (fun s => ExactRat.mul (nu s) (rK s)))
                (sumFin n (fun s => ExactRat.mul (nu s) (qPk s)))) := by
        refine eqv_trans (sumFin_congr _ _ (fun s => eqv_trans (mul_congr (eqv_refl _) (hPkBell s)) (mul_add _ _ _))) ?_
        exact sumFin_add _ _
      -- Substitute into hBalance pk and cancel ∑ nu * qPk!
      have hMain :
          Eqv (ExactRat.add (sumFin n (fun s => ExactRat.mul (muRem s) (pk s)))
                            (sumFin n (fun s => ExactRat.mul (nu s) (rK s))))
              (sumFin n (fun s => ExactRat.mul (c.alpha s) (pk s))) := by
        have hb := eqv_trans (add_congr (eqv_refl _) (eqv_symm hNuPk)) (eqv_symm (eqv_symm (hBalance pk)))
        -- A + (B + C) ≈ D + C  ==>  A + B ≈ D
        have hCancel : ∀ A B C D : ExactRat,
            Eqv (ExactRat.add A (ExactRat.add B C)) (ExactRat.add D C) →
            Eqv (ExactRat.add A B) D := by
          intro A B C D hEq
          have h1 : Eqv (sub (ExactRat.add (ExactRat.add A B) C) C) (sub (ExactRat.add D C) C) := by
            unfold sub
            exact add_congr (eqv_trans (add_assoc A B C) hEq) (eqv_refl _)
          have hSubCancel : ∀ X : ExactRat, Eqv (sub (ExactRat.add X C) C) X := by
            intro X
            have h0 : Eqv (sub C C) ExactRat.zero := by
              unfold sub neg
              refine eqv_trans (add_raw C _) ?_
              show (C.num * (C.den : Int) + (-C.num) * (C.den : Int)) * 1 = 0 * ((C.den * C.den : Nat) : Int)
              rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
            exact eqv_trans (sub_add_eq X C C) (eqv_trans (add_congr (eqv_refl X) h0) (add_zero X))
          exact eqv_trans (eqv_symm (hSubCancel (ExactRat.add A B))) (eqv_trans h1 (hSubCancel D))
        exact hCancel _ _ _ _ (eqv_trans (add_congr (eqv_refl _) (eqv_symm hNuPk)) (hBalance pk))
      -- Therefore acc(k) + ∑ muRem(s)*pk(s) ≈ alphaAbs(k) + ∑ alpha(s)*pk(s)
      have hAccK : Eqv (acc k) (ExactRat.add (c.alphaAbs k) (sumFin n (fun s => ExactRat.mul (nu s) (rK s)))) :=
        eqv_trans ((eqv_iff_prop _ _).mp (hAcc k))
          (add_congr (eqv_refl _) (vecGet_computeBuckets_eq c.rEdges nu k))
      have hExact :
          Eqv (ExactRat.add (acc k) (sumFin n (fun s => ExactRat.mul (muRem s) (pk s))))
              (ExactRat.add (c.alphaAbs k) (sumFin n (fun s => ExactRat.mul (c.alpha s) (pk s)))) := by
        refine eqv_trans (add_congr hAccK (eqv_refl _)) ?_
        refine eqv_trans (add_assoc _ _ _) ?_
        refine eqv_trans (add_congr (eqv_refl _) (add_comm _ _)) ?_
        exact add_congr (eqv_refl _) hMain
      -- 0 ≤ ∑ muRem(s)*pk(s) ≤ ∑ muRem(s) = rem
      have hResNn : Le ExactRat.zero (sumFin n (fun s => ExactRat.mul (muRem s) (pk s))) := by
        apply sumFin_nonneg
        intro s
        exact le_trans (le_of_eqv (eqv_symm (mul_zero (muRem s))))
          (mul_le_mul_of_nonneg_left (hMuNn s) (hPkUnit s).1)
      have hResLe : Le (sumFin n (fun s => ExactRat.mul (muRem s) (pk s))) rem := by
        refine le_trans (sumFin_le _ muRem (fun s => ?_)) (le_of_eqv (eqv_symm hRemEq))
        exact le_trans (mul_le_mul_of_nonneg_left (hMuNn s) (hPkUnit s).2) (le_of_eqv (mul_one _))
      have hLoBound : Le (acc k) (ExactRat.add (c.alphaAbs k) (sumFin n (fun s => ExactRat.mul (c.alpha s) (pk s)))) :=
        le_trans (le_of_eqv (eqv_symm (add_zero (acc k))))
          (le_trans (add_le_add (le_refl (acc k)) hResNn) (le_of_eqv hExact))
      have hHiBound : Le (ExactRat.add (c.alphaAbs k) (sumFin n (fun s => ExactRat.mul (c.alpha s) (pk s))))
                         (ExactRat.add (acc k) rem) :=
        le_trans (le_of_eqv (eqv_symm hExact)) (add_le_add (le_refl (acc k)) hResLe)
      refine ⟨le_trans ((le_iff_prop _ _).mp (hClaims k).1) hLoBound, hLoBound, hHiBound, ?_⟩
      intro hNonEmpty
      have hc := (hClaims k).2
      simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte] at hc
      exact le_trans hHiBound ((le_iff_prop _ _).mp hc)
    · -- Part 2: Empty category guard
      intro k hEmpty
      have hc := (hClaims k).2
      simp only [hEmpty, ↓reduceIte] at hc
      have hHi0 : Eqv (claimHi k) ExactRat.zero := (eqv_iff_prop _ _).mp hc
      simp only [catIsEmpty, Bool.and_eq_true, finAll_eq_true, List.all_eq_true,
        Bool.or_eq_true, Bool.not_eq_true'] at hEmpty
      rcases hEmpty with ⟨hAbs0, hNoR⟩
      have hAccK : Eqv (acc k) (ExactRat.add (c.alphaAbs k)
          (sumFin n (fun u => ExactRat.mul (nu u)
            (ExactRat.sumList ((c.rEdges u).map (fun (k', r) => if k' = k then r else ExactRat.zero)))))) :=
        eqv_trans ((eqv_iff_prop _ _).mp (hAcc k))
          (add_congr (eqv_refl _) (vecGet_computeBuckets_eq c.rEdges nu k))
      have hSumR0 : Eqv (sumFin n (fun u => ExactRat.mul (nu u)
          (ExactRat.sumList ((c.rEdges u).map (fun (k', r) => if k' = k then r else ExactRat.zero)))))
          ExactRat.zero := by
        refine eqv_trans (sumFin_congr _ (fun _ => ExactRat.zero) (fun u => ?_)) (sumFin_zero n)
        have hRow0 : Eqv (ExactRat.sumList ((c.rEdges u).map (fun (k', r) => if k' = k then r else ExactRat.zero)))
                         ExactRat.zero := by
          refine eqv_trans (sumList_congr (c.rEdges u) _ (fun _ => ExactRat.zero) (fun e he => ?_))
            (sumList_map_zero _)
          by_cases hk : e.1 = k
          · simp only [hk, ↓reduceIte]
            rcases hNoR u e he with hneq | hr0
            · rw [hk, beq_self_eq_true] at hneq; cases hneq
            · exact (eqv_iff_prop _ _).mp hr0
          · simp only [hk, ↓reduceIte]; exact eqv_refl _
        exact eqv_trans (mul_congr (eqv_refl _) hRow0) (mul_zero _)
      have hAcc0 : Eqv (acc k) ExactRat.zero :=
        eqv_trans hAccK (eqv_trans (add_congr ((eqv_iff_prop _ _).mp hAbs0) hSumR0) (add_zero _))
      exact ⟨hAcc0, hHi0⟩
    · -- Part 3: Total mass conservation ∑_k acc(k) + rem ≤ ∑ α_abs + ∑ α ≤ 1
      simp only [FinAbsorbingChain.wellFormed, Bool.and_eq_true, finAll_eq_true] at hwf
      rcases hwf with ⟨⟨⟨_, _⟩, hInitLe1⟩, hRows⟩
      -- ∑_k acc(k) ≈ ∑_k α_abs(k) + ∑_u ν(u) * (∑ R(u, ·))
      have hSumAcc :
          Eqv (sumFin m acc)
              (ExactRat.add (sumFin m c.alphaAbs)
                (sumFin n (fun u => ExactRat.mul (nu u)
                  (ExactRat.sumList ((c.rEdges u).map Prod.snd))))) := by
        have h1 : Eqv (sumFin m acc) (ExactRat.add (sumFin m c.alphaAbs) (sumFin m (vecGet accR))) := by
          refine eqv_trans (sumFin_congr _ _ (fun k => (eqv_iff_prop _ _).mp (hAcc k))) ?_
          exact sumFin_add _ _
        have h2 : Eqv (sumFin m (vecGet accR))
                      (sumFin n (fun u => ExactRat.mul (nu u)
                        (ExactRat.sumList ((c.rEdges u).map Prod.snd)))) := by
          have hb := sumFin_computeBuckets c.rEdges nu (fun _ => ExactRat.one)
          have hL : Eqv (sumFin m (fun k => ExactRat.mul (vecGet accR k) ExactRat.one))
                        (sumFin m (vecGet accR)) :=
            sumFin_congr _ _ (fun k => mul_one _)
          have hR : Eqv (sumFin n (fun u => ExactRat.mul (nu u)
                          (ExactRat.sumList ((c.rEdges u).map (fun e => ExactRat.mul e.2 ExactRat.one)))))
                        (sumFin n (fun u => ExactRat.mul (nu u)
                          (ExactRat.sumList ((c.rEdges u).map Prod.snd)))) :=
            sumFin_congr _ _ (fun u => mul_congr (eqv_refl _)
              (sumList_congr _ _ _ (fun e _ => mul_one e.2)))
          exact eqv_trans (eqv_symm hL) (eqv_trans hb hR)
        exact eqv_trans h1 (add_congr (eqv_refl _) h2)
      -- From hBalance (fun _ => 1):
      -- rem + ∑ ν ≈ ∑ α + ∑_u ν(u) * (∑ Q(u, ·))
      have hBal1 :
          Eqv (ExactRat.add rem (sumFin n nu))
              (ExactRat.add (sumFin n c.alpha)
                (sumFin n (fun u => ExactRat.mul (nu u)
                  (ExactRat.sumList ((c.qEdges u).map Prod.snd))))) := by
        have hb := hBalance (fun _ => ExactRat.one)
        have hL1 : Eqv (sumFin n (fun s => ExactRat.mul (muRem s) ExactRat.one)) rem :=
          eqv_trans (sumFin_congr _ _ (fun s => mul_one _)) (eqv_symm hRemEq)
        have hL2 : Eqv (sumFin n (fun s => ExactRat.mul (nu s) ExactRat.one)) (sumFin n nu) :=
          sumFin_congr _ _ (fun s => mul_one _)
        have hR1 : Eqv (sumFin n (fun s => ExactRat.mul (c.alpha s) ExactRat.one)) (sumFin n c.alpha) :=
          sumFin_congr _ _ (fun s => mul_one _)
        have hR2 : Eqv (sumFin n (fun u => ExactRat.mul (nu u)
                          (ExactRat.sumList ((c.qEdges u).map (fun e => ExactRat.mul e.2 ExactRat.one)))))
                       (sumFin n (fun u => ExactRat.mul (nu u)
                          (ExactRat.sumList ((c.qEdges u).map Prod.snd)))) :=
          sumFin_congr _ _ (fun u => mul_congr (eqv_refl _)
            (sumList_congr _ _ _ (fun e _ => mul_one e.2)))
        exact eqv_trans (eqv_symm (add_congr hL1 hL2)) (eqv_trans hb (add_congr hR1 hR2))
      -- By sub-stochasticity: ν(u) * (∑ Q + ∑ R) ≤ ν(u) * 1 = ν(u)
      have hSubStoch :
          Le (ExactRat.add
                (sumFin n (fun u => ExactRat.mul (nu u) (ExactRat.sumList ((c.qEdges u).map Prod.snd))))
                (sumFin n (fun u => ExactRat.mul (nu u) (ExactRat.sumList ((c.rEdges u).map Prod.snd)))))
             (sumFin n nu) := by
        refine le_trans (le_of_eqv (eqv_symm (sumFin_add _ _))) ?_
        apply sumFin_le
        intro u
        have hrow := (le_iff_prop _ _).mp (hRows u).2
        exact le_trans (le_of_eqv (eqv_symm (mul_add _ _ _)))
          (le_trans (mul_le_mul_of_nonneg_left (hNuNn u) hrow) (le_of_eqv (mul_one _)))
      -- Combine: (∑ acc + rem) + ∑ ν ≤ (∑ α + ∑ α_abs) + ∑ ν  ==>  ∑ acc + rem ≤ ∑ α + ∑ α_abs ≤ 1
      have hWithNu :
          Le (ExactRat.add (ExactRat.add (sumFin m acc) rem) (sumFin n nu))
             (ExactRat.add (ExactRat.add (sumFin n c.alpha) (sumFin m c.alphaAbs)) (sumFin n nu)) := by
        have hLHS :
            Eqv (ExactRat.add (ExactRat.add (sumFin m acc) rem) (sumFin n nu))
                (ExactRat.add (ExactRat.add (sumFin n c.alpha) (sumFin m c.alphaAbs))
                  (ExactRat.add
                    (sumFin n (fun u => ExactRat.mul (nu u) (ExactRat.sumList ((c.qEdges u).map Prod.snd))))
                    (sumFin n (fun u => ExactRat.mul (nu u) (ExactRat.sumList ((c.rEdges u).map Prod.snd)))))) := by
          let A := sumFin n c.alpha
          let B := sumFin m c.alphaAbs
          let SQ := sumFin n (fun u => ExactRat.mul (nu u) (ExactRat.sumList ((c.qEdges u).map Prod.snd)))
          let SR := sumFin n (fun u => ExactRat.mul (nu u) (ExactRat.sumList ((c.rEdges u).map Prod.snd)))
          refine eqv_trans (add_assoc (sumFin m acc) rem (sumFin n nu)) ?_
          refine eqv_trans (add_congr hSumAcc hBal1) ?_
          -- (B + SR) + (A + SQ) ≈ (A + B) + (SQ + SR)
          refine eqv_trans (add_comm (ExactRat.add B SR) (ExactRat.add A SQ)) ?_
          refine eqv_trans (eqv_symm (add_assoc _ _ _)) ?_
          refine eqv_trans (add_congr (add_assoc A SQ B) (eqv_refl _)) ?_
          refine eqv_trans (add_congr (add_congr (eqv_refl A) (add_comm SQ B)) (eqv_refl _)) ?_
          refine eqv_trans (add_congr (eqv_symm (add_assoc A B SQ)) (eqv_refl _)) ?_
          exact add_assoc (ExactRat.add A B) SQ SR
        exact le_trans (le_of_eqv hLHS) (add_le_add (le_refl _) hSubStoch)
      -- Cancel `+ sumFin n nu` from both sides via `sub`
      have hCancelLe : ∀ X Y Z : ExactRat, Le (ExactRat.add X Z) (ExactRat.add Y Z) → Le X Y := by
        intro X Y Z hle
        have hsub := sub_le_sub hle (le_refl Z)
        have hsc : ∀ W : ExactRat, Eqv (sub (ExactRat.add W Z) Z) W := by
          intro W
          have h0 : Eqv (sub Z Z) ExactRat.zero := by
            unfold sub neg
            refine eqv_trans (add_raw Z _) ?_
            show (Z.num * (Z.den : Int) + (-Z.num) * (Z.den : Int)) * 1 = 0 * ((Z.den * Z.den : Nat) : Int)
            rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]
          exact eqv_trans (sub_add_eq W Z Z) (eqv_trans (add_congr (eqv_refl W) h0) (add_zero W))
        exact le_trans (le_of_eqv (eqv_symm (hsc X))) (le_trans hsub (le_of_eqv (hsc Y)))
      exact le_trans (hCancelLe _ _ _ hWithNu) ((le_iff_prop _ _).mp hInitLe1)

end JaquayMetatheory.Cert
