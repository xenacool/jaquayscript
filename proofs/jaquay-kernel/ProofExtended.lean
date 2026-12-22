module
prelude
public import Expected
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas
import Anneal.MirWp
import Anneal.AiPcc.MirPcc
import Anneal.MirSymExec
import Anneal.MirSymExec.SymTree

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.Framework.StepWp Anneal.MirWp Anneal.AiPcc Anneal.AiPcc.AutoProve Anneal.MirTotal Anneal.MirSymExec Anneal.MirSymExecCall Anneal.MirSymExec.SymTree

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-!
# Official Google Anneal Proof for `jaquay-kernel` (`v1.rs` — Extended 20 Primitives)

1. Discharges `BodyVerified` (universal MIR fault-freedom across ALL valid inputs)
   for all 20 extended functions in `crates/jaquay-kernel/src/v1.rs`.
2. Discharges universal (`∀`) non-echo functional correctness specs across ALL inputs
   for all 20 functions plus direct MIR return-address codec bijectivity (`retAddrMirRoundTrip`).
-/

/-! ## General Helper Lemmas -/

private theorem decide_eq_of_iff {p q : Prop} [d1 : Decidable p] [d2 : Decidable q] (h : p ↔ q) :
    @decide p d1 = @decide q d2 := by
  cases d1 with
  | isTrue hp => cases d2 with | isTrue _ => rfl | isFalse hnq => exact False.elim (hnq (h.mp hp))
  | isFalse hnp => cases d2 with | isTrue hq => exact False.elim (hnp (h.mpr hq)) | isFalse _ => rfl

private theorem decide_eq_and_decide {p q r : Prop}
    [dp : Decidable p] [dq : Decidable q] [dr : Decidable r] (h : p ↔ q ∧ r) :
    @decide p dp = (@decide q dq && @decide r dr) := by
  cases dp with
  | isTrue hp =>
    have ⟨hq, hr⟩ := h.mp hp
    rw [decide_eq_true hq, decide_eq_true hr]; rfl
  | isFalse hnp =>
    cases dq with
    | isFalse _ => rfl
    | isTrue hq =>
      cases dr with
      | isFalse _ => rfl
      | isTrue hr => exact False.elim (hnp (h.mpr ⟨hq, hr⟩))

private theorem decide_eq_or_decide {p q r : Prop}
    [dp : Decidable p] [dq : Decidable q] [dr : Decidable r] (h : p ↔ q ∨ r) :
    @decide p dp = (@decide q dq || @decide r dr) := by
  cases dp with
  | isTrue hp =>
    cases h.mp hp with
    | inl hq => rw [decide_eq_true hq]; rfl
    | inr hr => rw [decide_eq_true hr]; cases @decide q dq <;> rfl
  | isFalse hnp =>
    cases dq with
    | isTrue hq => exact False.elim (hnp (h.mpr (Or.inl hq)))
    | isFalse _ =>
      cases dr with
      | isTrue hr => exact False.elim (hnp (h.mpr (Or.inr hr)))
      | isFalse _ => rfl

private theorem bv128_toNat_ofNat (n : Nat) :
    (BitVec.ofNat 128 n).toNat = n % Nat.pow 2 128 := rfl

private theorem nat_mod_lt_eq {a b : Nat} (h : a < b) : Nat.mod a b = a :=
  Nat.mod_eq_of_lt h

private theorem mod128_mod64 (n : Nat) :
    Nat.mod (n % Nat.pow 2 128) (intWidthModulus .i64) = n % 2 ^ 64 := by
  change (n % (18446744073709551616 * 18446744073709551616)) % 18446744073709551616 =
    n % 18446744073709551616
  omega

private theorem bv128_eq_of_toNat {a b : BitVec 128} (h : a.toNat = b.toNat) : a = b :=
  bitVec_eq_of_toNat_eq h

private theorem retagDefId_zero_mkState (ls : List LocalSlot) :
    retagDefId 0 (mkState 0 0 ls) = mkState 0 0 ls := rfl

private theorem toNat_lt_u16 {x : BitVec 128} (hx : truncateBits .i16 x = x) :
    x.toNat < Nat.pow 2 16 := by
  rw [← hx, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)

private theorem toNat_lt_u32 {x : BitVec 128} (hx : truncateBits .i32 x = x) :
    x.toNat < Nat.pow 2 32 := by
  rw [← hx, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)

private theorem toNat_lt_u64 {x : BitVec 128} (hx : truncateBits .i64 x = x) :
    x.toNat < Nat.pow 2 64 := by
  rw [← hx, toNat_truncateBits]; exact Nat.mod_lt _ (by decide)

private theorem toNat_lt_u128 (x : BitVec 128) : x.toNat < Nat.pow 2 128 := x.isLt

private theorem trunc128_eq (x : BitVec 128) : truncateBits .i128 x = x := by
  apply bv128_eq_of_toNat
  rw [toNat_truncateBits]
  exact nat_mod_lt_eq x.isLt

private theorem trunc_u16_ofNat {n : Nat} (hn : n < 65536) :
    truncateBits .i16 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply bv128_eq_of_toNat
  have h128 : n < Nat.pow 2 128 := Nat.lt_trans hn (by decide)
  rw [toNat_truncateBits, bv128_toNat_ofNat, Nat.mod_eq_of_lt h128]
  exact nat_mod_lt_eq hn

private theorem trunc_u64_ofNat {n : Nat} (hn : n < Nat.pow 2 64) :
    truncateBits .i64 (BitVec.ofNat 128 n) = BitVec.ofNat 128 n := by
  apply bv128_eq_of_toNat
  have h128 : n < Nat.pow 2 128 := Nat.lt_trans hn (by decide)
  rw [toNat_truncateBits, bv128_toNat_ofNat, Nat.mod_eq_of_lt h128]
  exact nat_mod_lt_eq hn

private theorem trunc16_127 : truncateBits .i16 (BitVec.ofNat 128 127) = BitVec.ofNat 128 127 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc16_128 : truncateBits .i16 (BitVec.ofNat 128 128) = BitVec.ofNat 128 128 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc16_255 : truncateBits .i16 (BitVec.ofNat 128 255) = BitVec.ofNat 128 255 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc16_256 : truncateBits .i16 (BitVec.ofNat 128 256) = BitVec.ofNat 128 256 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_0 : truncateBits .i32 (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_1 : truncateBits .i32 (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_2 : truncateBits .i32 (BitVec.ofNat 128 2) = BitVec.ofNat 128 2 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_3 : truncateBits .i32 (BitVec.ofNat 128 3) = BitVec.ofNat 128 3 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_7 : truncateBits .i32 (BitVec.ofNat 128 7) = BitVec.ofNat 128 7 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_64 : truncateBits .i32 (BitVec.ofNat 128 64) = BitVec.ofNat 128 64 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_128 : truncateBits .i32 (BitVec.ofNat 128 128) = BitVec.ofNat 128 128 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_192 : truncateBits .i32 (BitVec.ofNat 128 192) = BitVec.ofNat 128 192 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_256 : truncateBits .i32 (BitVec.ofNat 128 256) = BitVec.ofNat 128 256 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_0 : truncateBits .i64 (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_1 : truncateBits .i64 (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_127 : truncateBits .i64 (BitVec.ofNat 128 127) = BitVec.ofNat 128 127 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_255 : truncateBits .i64 (BitVec.ofNat 128 255) = BitVec.ofNat 128 255 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_32767 : truncateBits .i64 (BitVec.ofNat 128 32767) = BitVec.ofNat 128 32767 := by
  rw [← truncateBitsComp_eq]; rfl

private theorem i64MinInt_eq : Spec.i64MinInt = -9223372036854775808 := rfl
private theorem i64MaxInt_eq : Spec.i64MaxInt = 9223372036854775807 := rfl

private theorem i64Dec_bounds {x : BitVec 128} (hx : truncateBits .i64 x = x) :
    -9223372036854775808 ≤ Spec.i64Dec x ∧ Spec.i64Dec x ≤ 9223372036854775807 := by
  unfold Spec.i64Dec
  have hLtMod : (truncateBits .i64 x).toNat < intWidthModulus .i64 := by
    rw [toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
  rw [hx] at hLtMod
  cases Nat.lt_or_ge x.toNat (intWidthHalfModulus .i64) with
  | inl hLt =>
    rw [decodeScalar_signed_of_lt_half hLt]
    have hLt' : x.toNat < 9223372036854775808 := hLt
    rw [Int.ofNat_eq_natCast]; omega
  | inr hGe =>
    rw [decodeScalar_signed_of_ge_half hGe hLtMod]
    have hGe' : 9223372036854775808 ≤ x.toNat := hGe
    have hLt' : x.toNat < 18446744073709551616 := hLtMod
    change -9223372036854775808 ≤ Int.negSucc (18446744073709551616 - x.toNat - 1) ∧
           Int.negSucc (18446744073709551616 - x.toNat - 1) ≤ 9223372036854775807
    rw [Int.negSucc_eq]; omega

private theorem i128Dec_bvOfInt_of_bounds {v : Int}
    (hLo : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ v)
    (hHi : v < Int.ofNat (intWidthHalfModulus .i128)) :
    decodeScalar ⟨.i128, true, bvOfInt 128 v⟩ = v := by
  have hHalf : intWidthHalfModulus .i128 = Nat.pow 2 127 := by decide
  have hMod : intWidthModulus .i128 = Nat.pow 2 128 := by decide
  have hPow : Nat.pow 2 128 = 2 * Nat.pow 2 127 := by decide
  cases v with
  | ofNat n =>
    rw [hHalf] at hHi
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at hHi
    have hn : n < Nat.pow 2 127 := by omega
    have hn128 : n < Nat.pow 2 128 := by omega
    have hToNat : (bvOfInt 128 (Int.ofNat n)).toNat = n := by
      unfold bvOfInt intEmod
      rw [bv128_toNat_ofNat]
      change Nat.mod (Nat.mod n (Nat.pow 2 128)) (Nat.pow 2 128) = n
      rw [nat_mod_lt_eq hn128, nat_mod_lt_eq hn128]
    rw [decodeScalar_signed_of_lt_half (w := .i128) (by rw [hToNat, hHalf]; exact hn), hToNat]
  | negSucc m =>
    rw [hHalf] at hLo
    rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at hLo
    have hm : m < Nat.pow 2 127 := by omega
    have hm128 : m < Nat.pow 2 128 := by omega
    have hToNat : (bvOfInt 128 (Int.negSucc m)).toNat = Nat.pow 2 128 - (m + 1) := by
      unfold bvOfInt intEmod
      rw [bv128_toNat_ofNat]
      have hSub : (Int.subNatNat (Nat.pow 2 128) (Nat.succ (Nat.mod m (Nat.pow 2 128)))).toNat =
          Nat.pow 2 128 - (m + 1) := by
        rw [nat_mod_lt_eq hm128, Int.subNatNat_eq_coe]
        omega
      change Nat.mod (Int.subNatNat (Nat.pow 2 128) (Nat.succ (Nat.mod m (Nat.pow 2 128)))).toNat
        (Nat.pow 2 128) = Nat.pow 2 128 - (m + 1)
      rw [hSub, nat_mod_lt_eq (by omega)]
    have hGe : intWidthHalfModulus .i128 ≤ (bvOfInt 128 (Int.negSucc m)).toNat := by
      rw [hToNat, hHalf]; omega
    have hLt : (bvOfInt 128 (Int.negSucc m)).toNat < intWidthModulus .i128 := by
      rw [hToNat, hMod]; omega
    rw [decodeScalar_signed_of_ge_half hGe hLt, hToNat, hMod]
    have hEq : Nat.pow 2 128 - (Nat.pow 2 128 - (m + 1)) - 1 = m := by omega
    rw [hEq]

private theorem i64_bounds_in_i128 {v : Int}
    (h1 : -9223372036854775808 ≤ v) (h2 : v ≤ 9223372036854775807) :
    -(Int.ofNat (intWidthHalfModulus .i128)) ≤ v ∧ v < Int.ofNat (intWidthHalfModulus .i128) := by
  have hH : Int.ofNat (intWidthHalfModulus .i128) = 170141183460469231731687303715884105728 := rfl
  rw [hH]; omega

private theorem i64_mul_in_i128 {x y : Int}
    (hx1 : -9223372036854775808 ≤ x) (hx2 : x ≤ 9223372036854775807)
    (hy1 : -9223372036854775808 ≤ y) (hy2 : y ≤ 9223372036854775807) :
    -(Int.ofNat (intWidthHalfModulus .i128)) ≤ x * y ∧
      x * y < Int.ofNat (intWidthHalfModulus .i128) := by
  have hH : Int.ofNat (intWidthHalfModulus .i128) = 170141183460469231731687303715884105728 := rfl
  rw [hH]
  have hxAbs : x.natAbs ≤ 9223372036854775808 := by omega
  have hyAbs : y.natAbs ≤ 9223372036854775808 := by omega
  have hProd : (x * y).natAbs ≤ 9223372036854775808 * 9223372036854775808 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hxAbs hyAbs
  omega

private theorem i64_add_in_i128 {x y : Int}
    (hx1 : -9223372036854775808 ≤ x) (hx2 : x ≤ 9223372036854775807)
    (hy1 : -9223372036854775808 ≤ y) (hy2 : y ≤ 9223372036854775807) :
    -(Int.ofNat (intWidthHalfModulus .i128)) ≤ x + y ∧
      x + y < Int.ofNat (intWidthHalfModulus .i128) := by
  have hH : Int.ofNat (intWidthHalfModulus .i128) = 170141183460469231731687303715884105728 := rfl
  rw [hH]; omega

private theorem i64_sub_in_i128 {x y : Int}
    (hx1 : -9223372036854775808 ≤ x) (hx2 : x ≤ 9223372036854775807)
    (hy1 : -9223372036854775808 ≤ y) (hy2 : y ≤ 9223372036854775807) :
    -(Int.ofNat (intWidthHalfModulus .i128)) ≤ x - y ∧
      x - y < Int.ofNat (intWidthHalfModulus .i128) := by
  have hH : Int.ofNat (intWidthHalfModulus .i128) = 170141183460469231731687303715884105728 := rfl
  rw [hH]; omega

private theorem u64_mul_lt_u128 {a b : BitVec 128}
    (ha : truncateBits .i64 a = a) (hb : truncateBits .i64 b = b) :
    a.toNat * b.toNat < Nat.pow 2 128 := by
  have hA : a.toNat ≤ Nat.pow 2 64 - 1 := Nat.le_sub_one_of_lt (toNat_lt_u64 ha)
  have hB : b.toNat ≤ Nat.pow 2 64 - 1 := Nat.le_sub_one_of_lt (toNat_lt_u64 hb)
  have hLe : a.toNat * b.toNat ≤ (Nat.pow 2 64 - 1) * (Nat.pow 2 64 - 1) :=
    Nat.mul_le_mul hA hB
  have hMax : (Nat.pow 2 64 - 1) * (Nat.pow 2 64 - 1) < Nat.pow 2 128 := by decide
  exact Nat.lt_of_le_of_lt hLe hMax

/-! ## Operator & Cast Reduction Lemmas -/

private theorem evalCast_i64_to_i128 (a : BitVec 128) :
    evalIntToIntCast (.scalar ⟨.i64, true, a⟩) (.int .i128 true) =
      .ok (.scalar ⟨.i128, true, bvOfInt 128 (Spec.i64Dec a)⟩) := by
  unfold evalIntToIntCast intLikeBits Spec.i64Dec
  simp only [↓reduceIte]
  rw [trunc128_eq]
  have hEq : BitVec.ofNat 128 (bvOfInt 128 (decodeScalar ⟨.i64, true, a⟩)).toNat =
      bvOfInt 128 (decodeScalar ⟨.i64, true, a⟩) := by
    apply bv128_eq_of_toNat
    rw [bv128_toNat_ofNat]
    exact Nat.mod_eq_of_lt (bvOfInt 128 _).isLt
  rw [hEq]

private theorem evalCast_u64_to_u128 {a : BitVec 128} (ha : truncateBits .i64 a = a) :
    evalIntToIntCast (.scalar ⟨.i64, false, a⟩) (.int .i128 false) =
      .ok (.scalar ⟨.i128, false, a⟩) := by
  unfold evalIntToIntCast intLikeBits
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ha, trunc128_eq]
  have hEq : BitVec.ofNat 128 a.toNat = a := by
    apply bv128_eq_of_toNat; rw [bv128_toNat_ofNat]; exact Nat.mod_eq_of_lt a.isLt
  rw [hEq]

private theorem evalCast_u16_to_u64 {a : BitVec 128} (ha : truncateBits .i16 a = a) :
    evalIntToIntCast (.scalar ⟨.i16, false, a⟩) (.int .i64 false) =
      .ok (.scalar ⟨.i64, false, a⟩) := by
  unfold evalIntToIntCast intLikeBits
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ha]
  have hLt64 : a.toNat < Nat.pow 2 64 := Nat.lt_trans (toNat_lt_u16 ha) (by decide)
  have hEq : truncateBits .i64 (BitVec.ofNat 128 a.toNat) = a := by
    apply bv128_eq_of_toNat
    rw [toNat_truncateBits, bv128_toNat_ofNat, Nat.mod_eq_of_lt a.isLt]
    exact nat_mod_lt_eq hLt64
  rw [hEq]

private theorem evalCast_u64_to_u16 {a : BitVec 128} (ha : truncateBits .i64 a = a) :
    evalIntToIntCast (.scalar ⟨.i64, false, a⟩) (.int .i16 false) =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 (a.toNat % 65536)⟩) := by
  unfold evalIntToIntCast intLikeBits
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [ha]
  have hEq : truncateBits .i16 (BitVec.ofNat 128 a.toNat) = BitVec.ofNat 128 (a.toNat % 65536) := by
    apply bv128_eq_of_toNat
    rw [toNat_truncateBits, bv128_toNat_ofNat, bv128_toNat_ofNat, Nat.mod_eq_of_lt a.isLt]
    have hMod : a.toNat % 65536 < Nat.pow 2 128 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    rw [Nat.mod_eq_of_lt hMod]
    rfl
  rw [hEq]

private theorem evalBinOp_i128_mul (x y : Int)
    (hx : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ x ∧ x < Int.ofNat (intWidthHalfModulus .i128))
    (hy : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ y ∧ y < Int.ofNat (intWidthHalfModulus .i128)) :
    evalBinOp .mul (.scalar ⟨.i128, true, bvOfInt 128 x⟩) (.scalar ⟨.i128, true, bvOfInt 128 y⟩) =
      .ok (.scalar ⟨.i128, true, bvOfInt 128 (x * y)⟩) := by
  rw [evalBinOp_mul_eq .i128 true (bvOfInt 128 x) (bvOfInt 128 y)]
  rw [i128Dec_bvOfInt_of_bounds hx.1 hx.2, i128Dec_bvOfInt_of_bounds hy.1 hy.2, trunc128_eq]

private theorem evalBinOp_i128_add (x y : Int)
    (hx : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ x ∧ x < Int.ofNat (intWidthHalfModulus .i128))
    (hy : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ y ∧ y < Int.ofNat (intWidthHalfModulus .i128)) :
    evalBinOp .add (.scalar ⟨.i128, true, bvOfInt 128 x⟩) (.scalar ⟨.i128, true, bvOfInt 128 y⟩) =
      .ok (.scalar ⟨.i128, true, bvOfInt 128 (x + y)⟩) := by
  rw [evalBinOp_add_eq .i128 true (bvOfInt 128 x) (bvOfInt 128 y)]
  rw [i128Dec_bvOfInt_of_bounds hx.1 hx.2, i128Dec_bvOfInt_of_bounds hy.1 hy.2, trunc128_eq]

private theorem evalBinOp_i128_sub (x y : Int)
    (hx : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ x ∧ x < Int.ofNat (intWidthHalfModulus .i128))
    (hy : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ y ∧ y < Int.ofNat (intWidthHalfModulus .i128)) :
    evalBinOp .sub (.scalar ⟨.i128, true, bvOfInt 128 x⟩) (.scalar ⟨.i128, true, bvOfInt 128 y⟩) =
      .ok (.scalar ⟨.i128, true, bvOfInt 128 (x - y)⟩) := by
  rw [evalBinOp_sub_eq .i128 true (bvOfInt 128 x) (bvOfInt 128 y)]
  rw [i128Dec_bvOfInt_of_bounds hx.1 hx.2, i128Dec_bvOfInt_of_bounds hy.1 hy.2, trunc128_eq]

private theorem evalBinOp_i128_ge (x y : Int)
    (hx : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ x ∧ x < Int.ofNat (intWidthHalfModulus .i128))
    (hy : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ y ∧ y < Int.ofNat (intWidthHalfModulus .i128)) :
    evalBinOp .ge (.scalar ⟨.i128, true, bvOfInt 128 x⟩) (.scalar ⟨.i128, true, bvOfInt 128 y⟩) =
      .ok (.bool (decide (y ≤ x))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [i128Dec_bvOfInt_of_bounds hx.1 hx.2, i128Dec_bvOfInt_of_bounds hy.1 hy.2]
  exact congrArg (Except.ok ∘ Val.bool) (decide_eq_of_iff Iff.rfl)

private theorem evalBinOp_i128_le (x y : Int)
    (hx : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ x ∧ x < Int.ofNat (intWidthHalfModulus .i128))
    (hy : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ y ∧ y < Int.ofNat (intWidthHalfModulus .i128)) :
    evalBinOp .le (.scalar ⟨.i128, true, bvOfInt 128 x⟩) (.scalar ⟨.i128, true, bvOfInt 128 y⟩) =
      .ok (.bool (decide (x ≤ y))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [i128Dec_bvOfInt_of_bounds hx.1 hx.2, i128Dec_bvOfInt_of_bounds hy.1 hy.2]
  exact congrArg (Except.ok ∘ Val.bool) (decide_eq_of_iff Iff.rfl)

private theorem evalBinOp_i64_gt (a b : BitVec 128) :
    evalBinOp .gt (.scalar ⟨.i64, true, a⟩) (.scalar ⟨.i64, true, b⟩) =
      .ok (.bool (decide (Spec.i64Dec b < Spec.i64Dec a))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.i64Dec]
  exact congrArg (Except.ok ∘ Val.bool) (decide_eq_of_iff Iff.rfl)

private theorem evalBinOp_u128_mul {a b : BitVec 128}
    (ha : truncateBits .i64 a = a) (hb : truncateBits .i64 b = b) :
    evalBinOp .mul (.scalar ⟨.i128, false, a⟩) (.scalar ⟨.i128, false, b⟩) =
      .ok (.scalar ⟨.i128, false, BitVec.ofNat 128 (a.toNat * b.toNat)⟩) := by
  rw [evalBinOp_mul_eq .i128 false a b]
  rw [decodeScalar_unsigned_of_lt (w := .i128) (toNat_lt_u128 a),
      decodeScalar_unsigned_of_lt (w := .i128) (toNat_lt_u128 b), trunc128_eq]
  have hProdLt : a.toNat * b.toNat < Nat.pow 2 128 := u64_mul_lt_u128 ha hb
  have hBv : bvOfInt 128 (Int.ofNat a.toNat * Int.ofNat b.toNat) = BitVec.ofNat 128 (a.toNat * b.toNat) := by
    apply bv128_eq_of_toNat
    unfold bvOfInt intEmod
    rw [bv128_toNat_ofNat, bv128_toNat_ofNat]
    change Nat.mod (Nat.mod (a.toNat * b.toNat) (Nat.pow 2 128)) (Nat.pow 2 128) =
      (a.toNat * b.toNat) % Nat.pow 2 128
    rw [nat_mod_lt_eq hProdLt, nat_mod_lt_eq hProdLt, Nat.mod_eq_of_lt hProdLt]
  rw [hBv]

private theorem decode_u128_ofNat {n : Nat} (hn : n < Nat.pow 2 128) :
    decodeScalar ⟨.i128, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
  rw [decodeScalar_unsigned_of_lt (w := .i128) (by rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hn]; exact hn)]
  rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem evalBinOp_u128_le {x y : Nat} (hx : x < Nat.pow 2 128) (hy : y < Nat.pow 2 128) :
    evalBinOp .le (.scalar ⟨.i128, false, BitVec.ofNat 128 x⟩)
      (.scalar ⟨.i128, false, BitVec.ofNat 128 y⟩) =
      .ok (.bool (decide (x ≤ y))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decode_u128_ofNat hx, decode_u128_ofNat hy]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u128_lt {x y : Nat} (hx : x < Nat.pow 2 128) (hy : y < Nat.pow 2 128) :
    evalBinOp .lt (.scalar ⟨.i128, false, BitVec.ofNat 128 x⟩)
      (.scalar ⟨.i128, false, BitVec.ofNat 128 y⟩) =
      .ok (.bool (decide (x < y))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decode_u128_ofNat hx, decode_u128_ofNat hy]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u128_gt {x y : Nat} (hx : x < Nat.pow 2 128) (hy : y < Nat.pow 2 128) :
    evalBinOp .gt (.scalar ⟨.i128, false, BitVec.ofNat 128 x⟩)
      (.scalar ⟨.i128, false, BitVec.ofNat 128 y⟩) =
      .ok (.bool (decide (y < x))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decode_u128_ofNat hx, decode_u128_ofNat hy]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u128_eq {x y : Nat} (hx : x < Nat.pow 2 128) (hy : y < Nat.pow 2 128) :
    evalBinOp .eq (.scalar ⟨.i128, false, BitVec.ofNat 128 x⟩)
      (.scalar ⟨.i128, false, BitVec.ofNat 128 y⟩) =
      .ok (.bool (decide (x = y))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decode_u128_ofNat hx, decode_u128_ofNat hy]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u64_eq0 {a : BitVec 128} (ha : truncateBits .i64 a = a) :
    evalBinOp .eq (.scalar ⟨.i64, false, a⟩) (.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool (decide (a.toNat = 0))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u64 ha), decodeScalar_unsigned_of_lt (w := .i64) (by decide)]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by
    change Int.ofNat a.toNat = Int.ofNat 0 ↔ a.toNat = 0
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u64_ne0 {a : BitVec 128} (ha : truncateBits .i64 a = a) :
    evalBinOp .ne (.scalar ⟨.i64, false, a⟩) (.scalar ⟨.i64, false, BitVec.ofNat 128 0⟩) =
      .ok (.bool (decide (a.toNat ≠ 0))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u64 ha), decodeScalar_unsigned_of_lt (w := .i64) (by decide)]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by
    change (Int.ofNat a.toNat != Int.ofNat 0) = true ↔ a.toNat ≠ 0
    rw [bne_iff_ne, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u64_le {a b : BitVec 128}
    (ha : truncateBits .i64 a = a) (hb : truncateBits .i64 b = b) :
    evalBinOp .le (.scalar ⟨.i64, false, a⟩) (.scalar ⟨.i64, false, b⟩) =
      .ok (.bool (decide (a.toNat ≤ b.toNat))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u64 ha), decodeScalar_unsigned_of_lt (toNat_lt_u64 hb)]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u64_gt {a b : BitVec 128}
    (ha : truncateBits .i64 a = a) (hb : truncateBits .i64 b = b) :
    evalBinOp .gt (.scalar ⟨.i64, false, a⟩) (.scalar ⟨.i64, false, b⟩) =
      .ok (.bool (decide (b.toNat < a.toNat))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u64 ha), decodeScalar_unsigned_of_lt (toNat_lt_u64 hb)]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u16_lt_nat {a : BitVec 128} {n : Nat}
    (ha : truncateBits .i16 a = a) (hn : n < Nat.pow 2 16) :
    evalBinOp .lt (.scalar ⟨.i16, false, a⟩) (.scalar ⟨.i16, false, BitVec.ofNat 128 n⟩) =
      .ok (.bool (decide (a.toNat < n))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u16 ha)]
  have hn128 : n < Nat.pow 2 128 := Nat.lt_trans hn (by decide)
  rw [decodeScalar_unsigned_of_lt (w := .i16) (by rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hn128]; exact hn)]
  rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hn128]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u32_lt_nat {a : BitVec 128} {n : Nat}
    (ha : truncateBits .i32 a = a) (hn : n < Nat.pow 2 32) :
    evalBinOp .lt (.scalar ⟨.i32, false, a⟩) (.scalar ⟨.i32, false, BitVec.ofNat 128 n⟩) =
      .ok (.bool (decide (a.toNat < n))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u32 ha)]
  have hn128 : n < Nat.pow 2 128 := Nat.lt_trans hn (by decide)
  rw [decodeScalar_unsigned_of_lt (w := .i32) (by rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hn128]; exact hn)]
  rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hn128]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u32_sub_nat {a : BitVec 128} {n : Nat}
    (ha : truncateBits .i32 a = a) (hn : n ≤ a.toNat) :
    evalBinOp .sub (.scalar ⟨.i32, false, a⟩) (.scalar ⟨.i32, false, BitVec.ofNat 128 n⟩) =
      .ok (.scalar ⟨.i32, false, BitVec.ofNat 128 (a.toNat - n)⟩) := by
  have hA : a.toNat < Nat.pow 2 32 := toNat_lt_u32 ha
  have hn32 : n < Nat.pow 2 32 := Nat.lt_of_le_of_lt hn hA
  have hn128 : n < Nat.pow 2 128 := Nat.lt_trans hn32 (by decide)
  have hd32 : a.toNat - n < Nat.pow 2 32 := by omega
  have hd128 : a.toNat - n < Nat.pow 2 128 := Nat.lt_trans hd32 (by decide)
  rw [evalBinOp_sub_eq .i32 false a (BitVec.ofNat 128 n)]
  rw [decodeScalar_unsigned_of_lt hA,
      decodeScalar_unsigned_of_lt (w := .i32) (by rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hn128]; exact hn32),
      bv128_toNat_ofNat, Nat.mod_eq_of_lt hn128]
  have hSub : Int.ofNat a.toNat - Int.ofNat n = Int.ofNat (a.toNat - n) := by
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega
  rw [hSub]
  have hBv : truncateBits .i32 (bvOfInt 128 (Int.ofNat (a.toNat - n))) =
      BitVec.ofNat 128 (a.toNat - n) := by
    apply bv128_eq_of_toNat
    rw [toNat_truncateBits]; unfold bvOfInt intEmod
    rw [bv128_toNat_ofNat, bv128_toNat_ofNat]
    change Nat.mod (Nat.mod (Nat.mod (a.toNat - n) (Nat.pow 2 128)) (Nat.pow 2 128)) (Nat.pow 2 32) =
      (a.toNat - n) % Nat.pow 2 128
    rw [nat_mod_lt_eq hd128, nat_mod_lt_eq hd128, nat_mod_lt_eq hd32, Nat.mod_eq_of_lt hd128]
  rw [hBv]

private theorem evalBinOp_u64_bitOr (x y : BitVec 128) :
    evalBinOp .bitOr (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.scalar ⟨.i64, false, truncateBits .i64 (bvOr (truncateBits .i64 x) (truncateBits .i64 y))⟩) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq]

private theorem evalBinOp_u64_bitAnd (x y : BitVec 128) :
    evalBinOp .bitAnd (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64And (truncateBits .i64 x) (truncateBits .i64 y)⟩) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.u64And]

private theorem evalBinOp_u64_bitXor (x y : BitVec 128) :
    evalBinOp .bitXor (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64Xor (truncateBits .i64 x) (truncateBits .i64 y)⟩) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.u64Xor]

private theorem evalUnOp_u64_not (x : BitVec 128) :
    evalUnOp .not (.scalar ⟨.i64, false, x⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64Not x⟩) := by
  simp [evalUnOp, truncateScalar, Spec.u64Not]

private theorem trunc_u64Or (x y : BitVec 128) :
    truncateBits .i64 (truncateBits .i64 (bvOr x y)) = truncateBits .i64 (bvOr x y) :=
  truncateBits_idem .i64 _

private theorem trunc_u64And (x y : BitVec 128) :
    truncateBits .i64 (Spec.u64And x y) = Spec.u64And x y := truncateBits_idem .i64 _

private theorem trunc_u64Xor (x y : BitVec 128) :
    truncateBits .i64 (Spec.u64Xor x y) = Spec.u64Xor x y := truncateBits_idem .i64 _

private theorem trunc_u64Not (x : BitVec 128) :
    truncateBits .i64 (Spec.u64Not x) = Spec.u64Not x := truncateBits_idem .i64 _

private theorem testBit_u64_of_ge {x : BitVec 128} (hx : truncateBits .i64 x = x) {i : Nat}
    (hi : 64 ≤ i) : Nat.testBit x.toNat i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (toNat_lt_u64 hx) (Nat.pow_le_pow_right (by decide) hi))

private theorem testBit_u64Or (a b : BitVec 128) (i : Nat) :
    Nat.testBit (truncateBits .i64 (bvOr a b)).toNat i =
      (decide (i < 64) && (Nat.testBit a.toNat i || Nat.testBit b.toNat i)) := by
  unfold bvOr
  rw [toNat_truncateBits, bv128_toNat_ofNat, mod128_mod64]
  change ((a.toNat ||| b.toNat) % 2 ^ 64).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or]

private theorem u64Or_eq_zero_iff {x y : BitVec 128}
    (hx : truncateBits .i64 x = x) (hy : truncateBits .i64 y = y) :
    (truncateBits .i64 (bvOr x y)).toNat = 0 ↔ x.toNat = 0 ∧ y.toNat = 0 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq; intro i
      cases hi : decide (i < 64) with
      | true =>
        have h0 := congrArg (fun n => Nat.testBit n i) h
        rw [testBit_u64Or, hi, Bool.true_and, Nat.zero_testBit, Bool.or_eq_false_iff] at h0
        rw [Nat.zero_testBit]; exact h0.1
      | false =>
        rw [Nat.zero_testBit]; exact testBit_u64_of_ge hx (Nat.le_of_not_lt (of_decide_eq_false hi))
    · apply Nat.eq_of_testBit_eq; intro i
      cases hi : decide (i < 64) with
      | true =>
        have h0 := congrArg (fun n => Nat.testBit n i) h
        rw [testBit_u64Or, hi, Bool.true_and, Nat.zero_testBit, Bool.or_eq_false_iff] at h0
        rw [Nat.zero_testBit]; exact h0.2
      | false =>
        rw [Nat.zero_testBit]; exact testBit_u64_of_ge hy (Nat.le_of_not_lt (of_decide_eq_false hi))
  · intro ⟨hx0, hy0⟩
    apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_u64Or, hx0, hy0, Nat.zero_testBit, Bool.false_or, Bool.and_false]

private theorem u64_shr_testBit {w : BitVec 128} {k : Nat}
    (hw : truncateBits .i64 w = w) (hk : k < 64) :
    (Spec.u64And (truncateBits .i64 (bvOfInt 128 (intShiftRight (Int.ofNat w.toNat) k)))
      (BitVec.ofNat 128 1)).toNat ≠ 0 ↔ Nat.testBit w.toNat k = true := by
  have hW : w.toNat < Nat.pow 2 64 := toNat_lt_u64 hw
  have hShiftEq : Nat.shiftRight w.toNat k = w.toNat / 2 ^ k := Nat.shiftRight_eq_div_pow w.toNat k
  have hShiftLt : w.toNat / 2 ^ k < Nat.pow 2 64 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hW
  have hShift128 : w.toNat / 2 ^ k < Nat.pow 2 128 := Nat.lt_trans hShiftLt (by decide)
  have hShrToNat : (truncateBits .i64 (bvOfInt 128 (intShiftRight (Int.ofNat w.toNat) k))).toNat =
      w.toNat / 2 ^ k := by
    rw [toNat_truncateBits]
    unfold intShiftRight bvOfInt intEmod
    dsimp only
    rw [hShiftEq, bv128_toNat_ofNat]
    change Nat.mod (Nat.mod (Nat.mod (w.toNat / 2 ^ k) (Nat.pow 2 128)) (Nat.pow 2 128))
      (Nat.pow 2 64) = w.toNat / 2 ^ k
    rw [nat_mod_lt_eq hShift128, nat_mod_lt_eq hShift128, nat_mod_lt_eq hShiftLt]
  have hAndToNat :
      (Spec.u64And (truncateBits .i64 (bvOfInt 128 (intShiftRight (Int.ofNat w.toNat) k)))
        (BitVec.ofNat 128 1)).toNat = (w.toNat / 2 ^ k) % 2 := by
    unfold Spec.u64And bvAnd
    rw [toNat_truncateBits, bv128_toNat_ofNat, mod128_mod64, hShrToNat]
    change (((w.toNat / 2 ^ k) &&& 1) % 2 ^ 64) = (w.toNat / 2 ^ k) % 2
    have hMod1 : (w.toNat / 2 ^ k) &&& 1 = (w.toNat / 2 ^ k) % 2 := by
      simp [Nat.and_two_pow_sub_one_eq_mod]
    rw [hMod1]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  rw [hAndToNat, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hLt2 : (w.toNat / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
  omega

private theorem evalBinOp_u64_shr_nat_raw {x : BitVec 128} {r : BitVec 128} {n : Nat}
    (hx : truncateBits .i64 x = x)
    (hr : decodeScalar ⟨.i32, false, r⟩ = Int.ofNat n) (hn : n < 64) :
    evalBinOp .shr (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i32, false, r⟩) =
      .ok (.scalar ⟨.i64, false, truncateBits .i64 (bvOfInt 128 (intShiftRight (Int.ofNat x.toNat) n))⟩) := by
  dsimp only [evalBinOp]
  rw [ite_bool_true (b := BinOp.shr.isShift) rfl]
  dsimp only [evalShiftOp]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u64 hx), hr]
  have hMod : intEmod (Int.ofNat n) (Int.ofNat (IntWidth.bitWidth .i64)) = Int.ofNat n := by
    change Int.ofNat (n % 64) = Int.ofNat n; rw [Nat.mod_eq_of_lt hn]
  rw [hMod]
  dsimp only [Int.toNat]
  rw [truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.shr.isUnchecked)) (Bool.and_false _)]

private theorem evalBinOp_u64_shl_7 {x : BitVec 128} (hx : truncateBits .i64 x = x) :
    evalBinOp .shl (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i32, false, BitVec.ofNat 128 7⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 ((x.toNat * 128) % Nat.pow 2 64)⟩) := by
  dsimp only [evalBinOp]
  rw [ite_bool_true (b := BinOp.shl.isShift) rfl]
  dsimp only [evalShiftOp]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u64 hx),
      decodeScalar_unsigned_of_lt (w := .i32) (by decide)]
  have hMod : intEmod (Int.ofNat (BitVec.ofNat 128 7).toNat) (Int.ofNat (IntWidth.bitWidth .i64)) =
      Int.ofNat 7 := by decide
  rw [hMod]
  dsimp only [Int.toNat]
  rw [truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.shl.isUnchecked)) (Bool.and_false _)]
  have hEq : truncateBits .i64 (bvOfInt 128 (intShiftLeft (Int.ofNat x.toNat) 7)) =
      BitVec.ofNat 128 ((x.toNat * 128) % Nat.pow 2 64) := by
    apply bv128_eq_of_toNat
    rw [toNat_truncateBits]
    unfold intShiftLeft bvOfInt intEmod
    dsimp only
    have hShlEq : Nat.shiftLeft x.toNat 7 = x.toNat * 128 := by
      simpa using Nat.shiftLeft_eq x.toNat 7
    rw [hShlEq, bv128_toNat_ofNat, bv128_toNat_ofNat]
    have hX : x.toNat < Nat.pow 2 64 := toNat_lt_u64 hx
    have hMul128 : x.toNat * 128 < Nat.pow 2 128 := by
      have h1 : Nat.pow 2 64 * 128 < Nat.pow 2 128 := by decide
      have h2 : x.toNat * 128 < Nat.pow 2 64 * 128 := Nat.mul_lt_mul_of_pos_right hX (by decide)
      omega
    have hMod128 : (x.toNat * 128) % Nat.pow 2 64 < Nat.pow 2 128 :=
      Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    change Nat.mod (Nat.mod (Nat.mod (x.toNat * 128) (Nat.pow 2 128)) (Nat.pow 2 128)) (Nat.pow 2 64) =
      ((x.toNat * 128) % Nat.pow 2 64) % Nat.pow 2 128
    rw [nat_mod_lt_eq hMul128, nat_mod_lt_eq hMul128, Nat.mod_eq_of_lt hMod128]
    rfl
  rw [hEq]

private theorem evalBinOp_u64_shr_7 {x : BitVec 128} (hx : truncateBits .i64 x = x) :
    evalBinOp .shr (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i32, false, BitVec.ofNat 128 7⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 (x.toNat / 128)⟩) := by
  have hDec7 : decodeScalar ⟨.i32, false, BitVec.ofNat 128 7⟩ = Int.ofNat 7 := by
    rw [decodeScalar_unsigned_of_lt (w := .i32) (by decide)]; rfl
  rw [evalBinOp_u64_shr_nat_raw hx hDec7 (by decide)]
  have hEq : truncateBits .i64 (bvOfInt 128 (intShiftRight (Int.ofNat x.toNat) 7)) =
      BitVec.ofNat 128 (x.toNat / 128) := by
    apply bv128_eq_of_toNat
    have hX : x.toNat < Nat.pow 2 64 := toNat_lt_u64 hx
    have hDiv64 : x.toNat / 128 < Nat.pow 2 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hX
    have hDiv128 : x.toNat / 128 < Nat.pow 2 128 := Nat.lt_trans hDiv64 (by decide)
    rw [toNat_truncateBits]
    unfold intShiftRight bvOfInt intEmod
    dsimp only
    have hShrEq : Nat.shiftRight x.toNat 7 = x.toNat / 128 := by
      simpa using Nat.shiftRight_eq_div_pow x.toNat 7
    rw [hShrEq, bv128_toNat_ofNat, bv128_toNat_ofNat]
    change Nat.mod (Nat.mod (Nat.mod (x.toNat / 128) (Nat.pow 2 128)) (Nat.pow 2 128)) (Nat.pow 2 64) =
      (x.toNat / 128) % Nat.pow 2 128
    rw [nat_mod_lt_eq hDiv128, nat_mod_lt_eq hDiv128, nat_mod_lt_eq hDiv64, Nat.mod_eq_of_lt hDiv128]
  rw [hEq]

private theorem evalBinOp_u16_and_mask {x : BitVec 128} {k : Nat}
    (hx : truncateBits .i16 x = x) (hk : k ≤ 16) :
    evalBinOp .bitAnd (.scalar ⟨.i16, false, x⟩) (.scalar ⟨.i16, false, BitVec.ofNat 128 (2 ^ k - 1)⟩) =
      .ok (.scalar ⟨.i16, false, BitVec.ofNat 128 (x.toNat % 2 ^ k)⟩) := by
  have hMaskLt : 2 ^ k - 1 < 65536 := by
    have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk
    have : 0 < 2 ^ k := Nat.pow_pos (by decide)
    omega
  have hMask128 : 2 ^ k - 1 < Nat.pow 2 128 := Nat.lt_trans hMaskLt (by decide)
  have hEq : truncateBits .i16 (bvAnd x (BitVec.ofNat 128 (2 ^ k - 1))) =
      BitVec.ofNat 128 (x.toNat % 2 ^ k) := by
    apply bv128_eq_of_toNat
    unfold bvAnd
    rw [toNat_truncateBits, bv128_toNat_ofNat, bv128_toNat_ofNat, bv128_toNat_ofNat,
        Nat.mod_eq_of_lt hMask128]
    change ((x.toNat &&& (2 ^ k - 1)) % Nat.pow 2 128) % 65536 = (x.toNat % 2 ^ k) % Nat.pow 2 128
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have hResLt : x.toNat % 2 ^ k < 65536 := by
      have : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) hk
      omega
    have hRes128 : x.toNat % 2 ^ k < Nat.pow 2 128 := Nat.lt_trans hResLt (by decide)
    rw [Nat.mod_eq_of_lt hRes128, Nat.mod_eq_of_lt hResLt]
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, hx, trunc_u16_ofNat hMaskLt, hEq]

private theorem evalBinOp_u64_and_mask {x : BitVec 128} {k : Nat}
    (hx : truncateBits .i64 x = x) (hk : k ≤ 64) :
    evalBinOp .bitAnd (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, BitVec.ofNat 128 (2 ^ k - 1)⟩) =
      .ok (.scalar ⟨.i64, false, BitVec.ofNat 128 (x.toNat % 2 ^ k)⟩) := by
  have hMaskLt : 2 ^ k - 1 < Nat.pow 2 64 := by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
    have : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hP : 2 ^ 64 = Nat.pow 2 64 := rfl
    omega
  have hMask128 : 2 ^ k - 1 < Nat.pow 2 128 := Nat.lt_trans hMaskLt (by decide)
  have hEq : truncateBits .i64 (bvAnd x (BitVec.ofNat 128 (2 ^ k - 1))) =
      BitVec.ofNat 128 (x.toNat % 2 ^ k) := by
    apply bv128_eq_of_toNat
    unfold bvAnd
    rw [toNat_truncateBits, bv128_toNat_ofNat, bv128_toNat_ofNat, bv128_toNat_ofNat,
        Nat.mod_eq_of_lt hMask128]
    change ((x.toNat &&& (2 ^ k - 1)) % Nat.pow 2 128) % Nat.pow 2 64 = (x.toNat % 2 ^ k) % Nat.pow 2 128
    rw [Nat.and_two_pow_sub_one_eq_mod]
    have hResLt : x.toNat % 2 ^ k < Nat.pow 2 64 := by
      have : x.toNat % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hk
      have hP : 2 ^ 64 = Nat.pow 2 64 := rfl
      omega
    have hRes128 : x.toNat % 2 ^ k < Nat.pow 2 128 := Nat.lt_trans hResLt (by decide)
    rw [Nat.mod_eq_of_lt hRes128, Nat.mod_eq_of_lt hResLt]
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, hx, trunc_u64_ofNat hMaskLt, hEq]

private theorem pow2_add (m n : Nat) : 2 ^ (m + n) = 2 ^ m * 2 ^ n := by
  induction n with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih => rw [Nat.add_succ, Nat.pow_succ, ih, Nat.pow_succ, Nat.mul_assoc]

private theorem u64Or_shift7_add {a b : Nat} (ha : a < 256) (hb : b < 128) :
    truncateBits .i64 (bvOr (BitVec.ofNat 128 (a * 128)) (BitVec.ofNat 128 b)) =
      BitVec.ofNat 128 (a * 128 + b) := by
  apply bv128_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_u64Or]
  have ha128 : a * 128 < Nat.pow 2 128 := Nat.lt_trans (by omega : a * 128 < 32768) (by decide)
  have hb128 : b < Nat.pow 2 128 := Nat.lt_trans (by omega : b < 128) (by decide)
  have hab128 : a * 128 + b < Nat.pow 2 128 := Nat.lt_trans (by omega : a * 128 + b < 32768) (by decide)
  rw [bv128_toNat_ofNat, bv128_toNat_ofNat, bv128_toNat_ofNat,
      Nat.mod_eq_of_lt ha128, Nat.mod_eq_of_lt hb128, Nat.mod_eq_of_lt hab128]
  cases hi64 : decide (i < 64) with
  | true =>
    rw [Bool.true_and]
    cases hi : decide (i < 7) with
    | true =>
      have hi' : i < 7 := of_decide_eq_true hi
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      match i with
      | 0 =>
        have hA : (a * 128 / 2 ^ 0) % 2 = 0 := by omega
        have hS : (a * 128 + b) / 2 ^ 0 % 2 = b / 2 ^ 0 % 2 := by omega
        rw [hA, hS]; rfl
      | 1 =>
        have hA : (a * 128 / 2 ^ 1) % 2 = 0 := by omega
        have hS : (a * 128 + b) / 2 ^ 1 % 2 = b / 2 ^ 1 % 2 := by omega
        rw [hA, hS]; rfl
      | 2 =>
        have hA : (a * 128 / 2 ^ 2) % 2 = 0 := by omega
        have hS : (a * 128 + b) / 2 ^ 2 % 2 = b / 2 ^ 2 % 2 := by omega
        rw [hA, hS]; rfl
      | 3 =>
        have hA : (a * 128 / 2 ^ 3) % 2 = 0 := by omega
        have hS : (a * 128 + b) / 2 ^ 3 % 2 = b / 2 ^ 3 % 2 := by omega
        rw [hA, hS]; rfl
      | 4 =>
        have hA : (a * 128 / 2 ^ 4) % 2 = 0 := by omega
        have hS : (a * 128 + b) / 2 ^ 4 % 2 = b / 2 ^ 4 % 2 := by omega
        rw [hA, hS]; rfl
      | 5 =>
        have hA : (a * 128 / 2 ^ 5) % 2 = 0 := by omega
        have hS : (a * 128 + b) / 2 ^ 5 % 2 = b / 2 ^ 5 % 2 := by omega
        rw [hA, hS]; rfl
      | 6 =>
        have hA : (a * 128 / 2 ^ 6) % 2 = 0 := by omega
        have hS : (a * 128 + b) / 2 ^ 6 % 2 = b / 2 ^ 6 % 2 := by omega
        rw [hA, hS]; rfl
      | _ + 7 => omega
    | false =>
      have hGe : 7 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hi)
      have hB : Nat.testBit b i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hGe))
      have hSum : Nat.testBit (a * 128 + b) i = Nat.testBit (a * 128) i := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hPow : 2 ^ i = 128 * 2 ^ (i - 7) := by
          have hAdd : 7 + (i - 7) = i := by omega
          conv => lhs; rw [← hAdd, pow2_add]; rfl
        rw [hPow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
        have h1 : (a * 128 + b) / 128 = a := by omega
        have h2 : (a * 128) / 128 = a := by omega
        rw [h1, h2]
      rw [hB, Bool.or_false, hSum]
  | false =>
    rw [Bool.false_and]
    have hGe : 64 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hi64)
    have hLt64 : a * 128 + b < 2 ^ 64 := Nat.lt_trans (by omega : a * 128 + b < 32768) (by decide)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt64 (Nat.pow_le_pow_right (by decide : 0 < 2) hGe))).symm

/-! ## Generic `ValidEntryArgs` & `SymEnv` Infrastructure -/

private theorem valid_args_cons {ty : MirTy} {tys : List MirTy} {v : Val} {vs : List Val}
    (hv : checkVal v ty = true) (hvs : checkArgsMatch vs tys = true) :
    checkArgsMatch (v :: vs) (ty :: tys) = true := by
  rw [checkArgsMatch_cons_iff]
  exact ⟨v, vs, rfl, hv, hvs⟩

private theorem checkVal_u16 {x : BitVec 128} (hx : Spec.isU16 x) :
    checkVal (Spec.u16Val x) (MirTy.int .i16 false) = true := checkVal_int_iff.mpr ⟨x, rfl, hx⟩
private theorem checkVal_u32 {x : BitVec 128} (hx : Spec.isU32 x) :
    checkVal (Spec.u32Val x) (MirTy.int .i32 false) = true := checkVal_int_iff.mpr ⟨x, rfl, hx⟩
private theorem checkVal_u64 {x : BitVec 128} (hx : Spec.isU64 x) :
    checkVal (Spec.u64Val x) (MirTy.int .i64 false) = true := checkVal_int_iff.mpr ⟨x, rfl, hx⟩
private theorem checkVal_i64 {x : BitVec 128} (hx : Spec.isI64 x) :
    checkVal (Spec.i64Val x) (MirTy.int .i64 true) = true := checkVal_int_iff.mpr ⟨x, rfl, hx⟩

private def envList : List Val → SymEnv
  | [], _ => .bool false
  | v :: _, 0 => v
  | _ :: vs, n + 1 => envList vs n

private theorem envList_append_exact (pfx : List Val) (v : Val) (sfx : List Val) :
    envList (pfx ++ v :: sfx) pfx.length = v := by
  induction pfx with
  | nil => rfl
  | cons _ rest ih => exact ih

private def symArgsOf : List (IntWidth × Bool) → Nat → List SymVal
  | [], _ => []
  | (w, s) :: rest, i => .scalar (.var i w s) :: symArgsOf rest (i + 1)

private theorem bodyVerified_of_symExecTree {defId : DefId} {body : Body}
    {fuel : Nat} {symArgs : List SymVal} {t : SymPathTree}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmitted Captured.program body = true)
    (hNoCall : bodyHasAnyCall body = false)
    (hTree : symExecTree body fuel (symEntry body symArgs) = some t)
    (hCover : ∀ args, ValidEntryArgs body args →
      ∃ env : SymEnv, symArgs.map (SymVal.eval env) = args ∧
        SymTreeHolds (bodyProg body) env (fun _ => True) t) :
    BodyVerified Captured.program defId body (fun _ => True) := by
  refine ⟨hBody, hAdm, fun args hValid _ => ?_⟩
  let ⟨env, hMap, hHolds⟩ := hCover args hValid
  let ⟨k, hExecSt⟩ := symProgExecTree_sound hTree env hHolds
  have hStEq :
      SymProg.toState env
        { frames := [{ core := symEntry body symArgs, hdr := ⟨0, none, none, none⟩ }], conds := [] } =
      mkState 0 0 (initLocalsLoop body args 0 body.locals) := by
    rw [← hMap]
    simpa [symProgEntry, retagDefId_zero_mkState] using symProgEntry_toState 0 body symArgs env
  rw [hStEq] at hExecSt
  have hExecProg :
      execProg (entryProgForBody Captured.program defId) k { args := args }
        (fun o => ∃ v : Val, o = .returned ⟨v, ⟨[]⟩⟩ ∧ True) := by
    unfold execProg
    rw [initState_entryProgForBody hBody hAdm hValid]
    exact execOutcomeState_entryProg_of_noFault hBody
      (isSingleFrame0_mkState 0 0 _) hExecSt hNoCall
  exact (wellFormed_and_spec_of_wp_base (entryProgForBody Captured.program defId)
    { args := args } k _ (wpProg_of_execProg hExecProg)).1.1

private theorem bodyReturns_of_symExecTree {name : String} {defId : DefId} {body : Body}
    {fuel : Nat} {symArgs : List SymVal} {t : SymPathTree}
    {env : SymEnv} {args : List Val} {ret : Val}
    (hFind : Spec.findBodyIdx Captured.program name = some defId)
    (hGet : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmitted Captured.program body = true)
    (hNoCall : bodyHasAnyCall body = false)
    (hMap : symArgs.map (SymVal.eval env) = args)
    (hValid : ValidEntryArgs body args)
    (hTree : symExecTree body fuel (symEntry body symArgs) = some t)
    (hHolds : SymTreeHolds (bodyProg body) env (fun v => v = ret) t) :
    Spec.bodyReturns Captured.program name args ret := by
  unfold Spec.bodyReturns
  rw [hFind]
  let ⟨k, hExecSt⟩ := symProgExecTree_sound hTree env hHolds
  have hStEq :
      SymProg.toState env
        { frames := [{ core := symEntry body symArgs, hdr := ⟨0, none, none, none⟩ }], conds := [] } =
      mkState 0 0 (initLocalsLoop body args 0 body.locals) := by
    rw [← hMap]
    simpa [symProgEntry, retagDefId_zero_mkState] using symProgEntry_toState 0 body symArgs env
  rw [hStEq] at hExecSt
  have hExecPost :
      execOutcomeState (bodyProg body) (fun o => o = .returned ⟨ret, ⟨[]⟩⟩) (fun _ => False) k
        (mkState 0 0 (initLocalsLoop body args 0 body.locals)) :=
    execStepPred_mono
      (fun _ o ⟨v, hoEq, hvEq⟩ => by subst hoEq; subst hvEq; rfl)
      (fun _ _ h => h) hExecSt
  have hExecProg :
      execProg (entryProgForBody Captured.program defId) k { args := args }
        (fun o => o = .returned ⟨ret, ⟨[]⟩⟩) := by
    unfold execProg
    rw [initState_entryProgForBody hGet hAdm hValid]
    exact execOutcomeState_entryProg_of_noFault hGet
      (isSingleFrame0_mkState 0 0 _) hExecPost hNoCall
  have hAll := spec_and_behavior_of_wp_eq (wpProg_of_execProg hExecProg)
  exact ⟨hAll.2.2.2 _ rfl, hAll.2.2.1, hAll.2.1⟩

private theorem eval_symArgs_of_valid {tys : List (IntWidth × Bool)} {args : List Val}
    (hMatch : checkArgsMatch args (tys.map fun p => MirTy.int p.1 p.2) = true) :
    (symArgsOf tys 0).map (SymVal.eval (envList args)) = args := by
  suffices ∀ (pfx : List Val),
      (symArgsOf tys pfx.length).map (SymVal.eval (envList (pfx ++ args))) = args by
    exact this []
  induction tys generalizing args with
  | nil =>
    intro pfx
    have hNil : args = [] := checkArgsMatch_nil_iff.mp hMatch
    subst hNil; rfl
  | cons p rest ih =>
    intro pfx
    rw [List.map_cons, checkArgsMatch_cons_iff] at hMatch
    let ⟨v, vs, hEq, hv, hRest⟩ := hMatch
    subst hEq
    let ⟨bits, hVb, hTr⟩ := checkVal_int_iff.mp hv
    subst hVb
    simp only [symArgsOf, List.map_cons]
    have hHead : SymVal.eval (envList (pfx ++ Val.scalar ⟨p.1, p.2, bits⟩ :: vs))
        (.scalar (.var pfx.length p.1 p.2)) = .scalar ⟨p.1, p.2, bits⟩ := by
      rw [SymVal.eval, SymScalar.eval, envList_append_exact]
      dsimp only
      rw [truncateBitsComp_eq, hTr]
    have hTail := ih hRest (pfx ++ [Val.scalar ⟨p.1, p.2, bits⟩])
    have hLen : (pfx ++ [Val.scalar ⟨p.1, p.2, bits⟩]).length = pfx.length + 1 := by simp
    have hApp : (pfx ++ [Val.scalar ⟨p.1, p.2, bits⟩]) ++ vs = pfx ++ Val.scalar ⟨p.1, p.2, bits⟩ :: vs := by
      simp
    rw [hLen, hApp] at hTail
    rw [hHead, hTail]

private theorem bodyVerified_by_symTree {defId : DefId} {body : Body}
    {fuel : Nat} {tys : List (IntWidth × Bool)} {t : SymPathTree}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmitted Captured.program body = true)
    (hNoCall : bodyHasAnyCall body = false)
    (hArgTys : (body.locals.drop 1).take body.argumentCount = tys.map fun p => MirTy.int p.1 p.2)
    (hTree : symExecTree body fuel (symEntry body (symArgsOf tys 0)) = some t)
    (hAllTrue : ∀ env : SymEnv, SymTreeHolds (bodyProg body) env (fun _ => True) t) :
    BodyVerified Captured.program defId body (fun _ => True) := by
  refine bodyVerified_of_symExecTree hBody hAdm hNoCall hTree fun args hValid => ?_
  unfold ValidEntryArgs at hValid
  rw [hArgTys] at hValid
  exact ⟨envList args, eval_symArgs_of_valid hValid, hAllTrue (envList args)⟩

/-! ## Universal `BodyVerified` Across All 20 Extended Bodies -/

private theorem verified_all_bodies :
    ∀ id body,
      Trusted.MirSemantics.getElem? Captured.program.bodies id = some body →
      BodyVerified Captured.program id body (fun _ => True) := by
  intro id body found
  match id with
  | 0 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i16, false), (.i16, false)]) (fuel := 32)
      rfl rfl rfl rfl (rfl : symExecTree _ 32 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 1 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i16, false), (.i16, false)]) (fuel := 32)
      rfl rfl rfl rfl (rfl : symExecTree _ 32 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 2 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false)]) (fuel := 32)
      rfl rfl rfl rfl (rfl : symExecTree _ 32 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 3 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false)]) (fuel := 32)
      rfl rfl rfl rfl (rfl : symExecTree _ 32 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 4 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, true), (.i64, true)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 5 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, true), (.i64, true), (.i64, true), (.i64, true)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 6 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, true), (.i64, true), (.i64, true), (.i64, true)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 7 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, true), (.i64, true), (.i64, true), (.i64, true)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 8 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false)]) (fuel := 32)
      rfl rfl rfl rfl (rfl : symExecTree _ 32 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 9 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false), (.i32, false)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 10 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false),
                                           (.i64, false), (.i64, false), (.i64, false), (.i64, false)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 11 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false),
                                           (.i64, false), (.i64, false), (.i64, false), (.i64, false)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 12 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false),
                                           (.i64, false), (.i64, false), (.i64, false), (.i64, false),
                                           (.i64, false), (.i64, false), (.i64, false), (.i64, false)]) (fuel := 128)
      rfl rfl rfl rfl (rfl : symExecTree _ 128 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 13 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false)]) (fuel := 32)
      rfl rfl rfl rfl (rfl : symExecTree _ 32 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 14 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 15 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 16 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false)]) (fuel := 64)
      rfl rfl rfl rfl (rfl : symExecTree _ 64 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 17 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false), (.i64, false)]) (fuel := 128)
      rfl rfl rfl rfl (rfl : symExecTree _ 128 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 18 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false),
                                           (.i64, false), (.i64, false), (.i64, false)]) (fuel := 256)
      rfl rfl rfl rfl (rfl : symExecTree _ 256 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | 19 =>
    have same : _ = body := Option.some.inj found; subst body
    exact bodyVerified_by_symTree (tys := [(.i64, false), (.i64, false), (.i64, false),
                                           (.i64, false), (.i64, false), (.i64, false)]) (fuel := 256)
      rfl rfl rfl rfl (rfl : symExecTree _ 256 _ = some _)
      (fun _ => by dsimp only [SymTreeHolds]; repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _))
  | _ + 20 => cases found

/-! ## Group 1: Packed 15-Bit Return-Address Codec -/

private theorem prove_retAddrValid : Spec.retAddrValidSpec Captured.program := by
  intro node stmt hN hS
  let args := [Spec.u16Val node, Spec.u16Val stmt]
  have hValid : ValidEntryArgs Captured.body_0 args := by
    unfold ValidEntryArgs; exact valid_args_cons (checkVal_u16 hN) (valid_args_cons (checkVal_u16 hS) rfl)
  refine bodyReturns_of_symExecTree
    (name := "ret_addr_valid") (defId := 0) (body := Captured.body_0) (fuel := 32)
    (symArgs := symArgsOf [(.i16, false), (.i16, false)] 0) (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_0 32 _ = some _) ?_
  unfold Spec.isU16 at hN hS
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    truncateBitsComp_eq, envList, args, Spec.u16Val, hN, hS, trunc16_256, trunc16_128,
    evalBinOp_u16_lt_nat hN (by decide : 256 < Nat.pow 2 16),
    evalBinOp_u16_lt_nat hS (by decide : 128 < Nat.pow 2 16)]
  refine ⟨fun hF => ⟨rfl, by simp [hF]⟩, fun hT => ⟨rfl, by simp [hT]⟩⟩

private theorem prove_encodeRetAddrRaw : Spec.encodeRetAddrRawSpec Captured.program := by
  intro node stmt hN hS
  let args := [Spec.u16Val node, Spec.u16Val stmt]
  have hValid : ValidEntryArgs Captured.body_1 args := by
    unfold ValidEntryArgs; exact valid_args_cons (checkVal_u16 hN) (valid_args_cons (checkVal_u16 hS) rfl)
  refine bodyReturns_of_symExecTree
    (name := "encode_ret_addr_raw") (defId := 1) (body := Captured.body_1) (fuel := 32)
    (symArgs := symArgsOf [(.i16, false), (.i16, false)] 0) (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_1 32 _ = some _) ?_
  unfold Spec.isU16 at hN hS
  dsimp only [SymTreeHolds]
  have hNLt : node.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  have hSLt : stmt.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  have hNMod := trunc_u16_ofNat (Nat.lt_trans hNLt (by decide : 256 < 65536))
  have hSMod := trunc_u16_ofNat (Nat.lt_trans hSLt (by decide : 128 < 65536))
  have hNMod64 := trunc_u64_ofNat (Nat.lt_trans hNLt (by decide : 256 < Nat.pow 2 64))
  have hSMod64 := trunc_u64_ofNat (Nat.lt_trans hSLt (by decide : 128 < Nat.pow 2 64))
  have hNToNat : (BitVec.ofNat 128 (node.toNat % 256)).toNat = node.toNat % 256 := by
    rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hNLt (by decide))]
  have hShlLt : (node.toNat % 256) * 128 < Nat.pow 2 64 := by
    have : (node.toNat % 256) * 128 < 256 * 128 := Nat.mul_lt_mul_of_pos_right hNLt (by decide)
    exact Nat.lt_trans this (by decide)
  have hShl64 := trunc_u64_ofNat hShlLt
  refine ⟨rfl, ?_⟩
  simp only [SymVal.eval, SymScalar.eval, evalBinOpComp_eq, evalIntToIntCastComp_eq,
    truncateBitsComp_eq, envList, args, Spec.u16Val, Spec.u64Val, hN, hS,
    trunc16_255, trunc16_127, trunc32_7]
  rw [show BitVec.ofNat 128 255 = BitVec.ofNat 128 (2 ^ 8 - 1) from rfl,
      show BitVec.ofNat 128 127 = BitVec.ofNat 128 (2 ^ 7 - 1) from rfl,
      evalBinOp_u16_and_mask hN (by decide : 8 ≤ 16),
      evalBinOp_u16_and_mask hS (by decide : 7 ≤ 16)]
  dsimp only
  rw [evalCast_u16_to_u64 hNMod, evalCast_u16_to_u64 hSMod]
  dsimp only
  rw [evalBinOp_u64_shl_7 hNMod64, hNToNat, Nat.mod_eq_of_lt hShlLt]
  dsimp only
  rw [evalBinOp_u64_bitOr, hShl64, hSMod64, u64Or_shift7_add hNLt hSLt]

private theorem prove_decodeRetAddrNode : Spec.decodeRetAddrNodeSpec Captured.program := by
  intro r hR
  let args := [Spec.u64Val r]
  have hValid : ValidEntryArgs Captured.body_2 args := by
    unfold ValidEntryArgs; exact valid_args_cons (checkVal_u64 hR) rfl
  refine bodyReturns_of_symExecTree
    (name := "decode_ret_addr_node") (defId := 2) (body := Captured.body_2) (fuel := 32)
    (symArgs := symArgsOf [(.i64, false)] 0) (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_2 32 _ = some _) ?_
  unfold Spec.isU64 at hR
  dsimp only [SymTreeHolds]
  have hMaskLt : r.toNat % 32768 < 32768 := Nat.mod_lt _ (by decide)
  have hMask64 := trunc_u64_ofNat (Nat.lt_trans hMaskLt (by decide : 32768 < Nat.pow 2 64))
  have hMaskToNat : (BitVec.ofNat 128 (r.toNat % 32768)).toNat = r.toNat % 32768 := by
    rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hMaskLt (by decide))]
  have hDivLt256 : (r.toNat % 32768) / 128 < 256 := by omega
  have hDiv64 := trunc_u64_ofNat (Nat.lt_trans hDivLt256 (by decide : 256 < Nat.pow 2 64))
  have hDivToNat : (BitVec.ofNat 128 ((r.toNat % 32768) / 128)).toNat = (r.toNat % 32768) / 128 := by
    rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hDivLt256 (by decide))]
  refine ⟨rfl, ?_⟩
  simp only [SymVal.eval, SymScalar.eval, evalBinOpComp_eq, evalIntToIntCastComp_eq,
    truncateBitsComp_eq, envList, args, Spec.u64Val, Spec.u16Val, hR,
    trunc64_32767, trunc64_255, trunc32_7]
  rw [show BitVec.ofNat 128 32767 = BitVec.ofNat 128 (2 ^ 15 - 1) from rfl,
      evalBinOp_u64_and_mask hR (by decide : 15 ≤ 64)]
  dsimp only
  rw [evalBinOp_u64_shr_7 hMask64, hMaskToNat]
  dsimp only
  rw [show BitVec.ofNat 128 255 = BitVec.ofNat 128 (2 ^ 8 - 1) from rfl,
      evalBinOp_u64_and_mask hDiv64 (by decide : 8 ≤ 64), hDivToNat, Nat.mod_eq_of_lt hDivLt256]
  dsimp only
  rw [evalCast_u64_to_u16 hDiv64, hDivToNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hDivLt256 (by decide : 256 < 65536))]

private theorem prove_decodeRetAddrStmt : Spec.decodeRetAddrStmtSpec Captured.program := by
  intro r hR
  let args := [Spec.u64Val r]
  have hValid : ValidEntryArgs Captured.body_3 args := by
    unfold ValidEntryArgs; exact valid_args_cons (checkVal_u64 hR) rfl
  refine bodyReturns_of_symExecTree
    (name := "decode_ret_addr_stmt") (defId := 3) (body := Captured.body_3) (fuel := 32)
    (symArgs := symArgsOf [(.i64, false)] 0) (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_3 32 _ = some _) ?_
  unfold Spec.isU64 at hR
  dsimp only [SymTreeHolds]
  have hModLt : r.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  have hMod64 := trunc_u64_ofNat (Nat.lt_trans hModLt (by decide : 128 < Nat.pow 2 64))
  have hModToNat : (BitVec.ofNat 128 (r.toNat % 128)).toNat = r.toNat % 128 := by
    rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hModLt (by decide))]
  refine ⟨rfl, ?_⟩
  simp only [SymVal.eval, SymScalar.eval, evalBinOpComp_eq, evalIntToIntCastComp_eq,
    truncateBitsComp_eq, envList, args, Spec.u64Val, Spec.u16Val, hR, trunc64_127]
  rw [show BitVec.ofNat 128 127 = BitVec.ofNat 128 (2 ^ 7 - 1) from rfl,
      evalBinOp_u64_and_mask hR (by decide : 7 ≤ 64)]
  dsimp only
  rw [evalCast_u64_to_u16 hMod64, hModToNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hModLt (by decide : 128 < 65536))]

private theorem prove_retAddrMirRoundTrip : Spec.retAddrMirRoundTripSpec Captured.program := by
  constructor
  · intro node stmt hN hS hNLt hSLt
    let enc := BitVec.ofNat 128 ((node.toNat % 256) * 128 + stmt.toNat % 128)
    have hVal : (node.toNat % 256) * 128 + stmt.toNat % 128 = node.toNat * 128 + stmt.toNat := by omega
    have hSumLt : (node.toNat % 256) * 128 + stmt.toNat % 128 < 32768 := by omega
    have hSum128 : (node.toNat % 256) * 128 + stmt.toNat % 128 < Nat.pow 2 128 :=
      Nat.lt_trans hSumLt (by decide)
    have hEncNat : enc.toNat = node.toNat * 128 + stmt.toNat := by
      change ((node.toNat % 256) * 128 + stmt.toNat % 128) % Nat.pow 2 128 = _
      rw [Nat.mod_eq_of_lt hSum128]; omega
    have hEncLt : enc.toNat < 32768 := by omega
    have hEncU64 : Spec.isU64 enc := trunc_u64_ofNat (Nat.lt_trans hSumLt (by decide : 32768 < Nat.pow 2 64))
    refine ⟨enc, hEncU64, hEncLt, prove_encodeRetAddrRaw node stmt hN hS, ?_, ?_⟩
    · have hDec := prove_decodeRetAddrNode enc hEncU64
      have hEq : BitVec.ofNat 128 ((enc.toNat % 32768) / 128) = node := by
        apply bv128_eq_of_toNat
        rw [bv128_toNat_ofNat, hEncNat, Nat.mod_eq_of_lt (by omega : node.toNat * 128 + stmt.toNat < 32768)]
        have hDiv : (node.toNat * 128 + stmt.toNat) / 128 = node.toNat := by omega
        rw [hDiv, Nat.mod_eq_of_lt (Nat.lt_trans hNLt (by decide))]
      rw [hEq] at hDec; exact hDec
    · have hDec := prove_decodeRetAddrStmt enc hEncU64
      have hEq : BitVec.ofNat 128 (enc.toNat % 128) = stmt := by
        apply bv128_eq_of_toNat
        rw [bv128_toNat_ofNat, hEncNat]
        have hMod : (node.toNat * 128 + stmt.toNat) % 128 = stmt.toNat := by omega
        rw [hMod, Nat.mod_eq_of_lt (Nat.lt_trans hSLt (by decide))]
      rw [hEq] at hDec; exact hDec
  · intro r hR
    let n := BitVec.ofNat 128 ((r.toNat % 32768) / 128)
    let s := BitVec.ofNat 128 (r.toNat % 128)
    have hNLt : (r.toNat % 32768) / 128 < 256 := by have := Nat.mod_lt r.toNat (by decide : 0 < 32768); omega
    have hSLt : r.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
    have hNU16 : Spec.isU16 n := trunc_u16_ofNat (Nat.lt_trans hNLt (by decide : 256 < 65536))
    have hSU16 : Spec.isU16 s := trunc_u16_ofNat (Nat.lt_trans hSLt (by decide : 128 < 65536))
    refine ⟨n, s, hNU16, hSU16, prove_decodeRetAddrNode r hR, prove_decodeRetAddrStmt r hR, ?_⟩
    have hEnc := prove_encodeRetAddrRaw n s hNU16 hSU16
    have hEq : BitVec.ofNat 128 ((n.toNat % 256) * 128 + s.toNat % 128) =
        BitVec.ofNat 128 (r.toNat % 32768) := by
      apply bv128_eq_of_toNat
      have hn : n.toNat = (r.toNat % 32768) / 128 := by
        rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hNLt (by decide))]
      have hs : s.toNat = r.toNat % 128 := by
        rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hSLt (by decide))]
      rw [hn, hs, Nat.mod_eq_of_lt hNLt, Nat.mod_eq_of_lt hSLt]
      have hCombine : (r.toNat % 32768) / 128 * 128 + r.toNat % 128 = r.toNat % 32768 := by omega
      rw [hCombine]
    rw [hEq] at hEnc; exact hEnc

/-! ## Group 2: Checked Signed 64-Bit Multiplication & Bounded Range Predicates -/

private theorem prove_checkedMulSafe : Spec.checkedMulSafeSpec Captured.program := by
  intro a b hA hB
  let args := [Spec.i64Val a, Spec.i64Val b]
  have hValid : ValidEntryArgs Captured.body_4 args := by
    unfold ValidEntryArgs; exact valid_args_cons (checkVal_i64 hA) (valid_args_cons (checkVal_i64 hB) rfl)
  refine bodyReturns_of_symExecTree
    (name := "checked_mul_safe") (defId := 4) (body := Captured.body_4) (fuel := 64)
    (symArgs := symArgsOf [(.i64, true), (.i64, true)] 0) (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_4 64 _ = some _) ?_
  unfold Spec.isI64 at hA hB
  have hAB := i64Dec_bounds hA
  have hBB := i64Dec_bounds hB
  have hA128 := i64_bounds_in_i128 hAB.1 hAB.2
  have hB128 := i64_bounds_in_i128 hBB.1 hBB.2
  have hP128 := i64_mul_in_i128 hAB.1 hAB.2 hBB.1 hBB.2
  have hMin128 : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ Spec.i64MinInt ∧
      Spec.i64MinInt < Int.ofNat (intWidthHalfModulus .i128) :=
    i64_bounds_in_i128 (by rw [i64MinInt_eq]; omega) (by rw [i64MinInt_eq]; omega)
  have hMax128 : -(Int.ofNat (intWidthHalfModulus .i128)) ≤ Spec.i64MaxInt ∧
      Spec.i64MaxInt < Int.ofNat (intWidthHalfModulus .i128) :=
    i64_bounds_in_i128 (by rw [i64MaxInt_eq]; omega) (by rw [i64MaxInt_eq]; omega)
  have hMinTr : truncateBits .i64 (BitVec.ofNat 128 9223372036854775808) = BitVec.ofNat 128 9223372036854775808 := by
    rw [← truncateBitsComp_eq]; rfl
  have hMaxTr : truncateBits .i64 (BitVec.ofNat 128 9223372036854775807) = BitVec.ofNat 128 9223372036854775807 := by
    rw [← truncateBitsComp_eq]; rfl
  have hMinC : BitVec.ofNat 128
      (bvOfIntComp 128 (decodeScalarComp ⟨.i64, true, BitVec.ofNat 128 9223372036854775808⟩)).toNat =
      bvOfInt 128 Spec.i64MinInt := by apply bv128_eq_of_toNat; decide
  have hMaxC : BitVec.ofNat 128
      (bvOfIntComp 128 (decodeScalarComp ⟨.i64, true, BitVec.ofNat 128 9223372036854775807⟩)).toNat =
      bvOfInt 128 Spec.i64MaxInt := by apply bv128_eq_of_toNat; decide
  have hMinBv : BitVec.ofNat 128 340282366920938463454151235394913435648 = bvOfInt 128 Spec.i64MinInt := by
    apply bv128_eq_of_toNat; decide
  have hMaxBv : BitVec.ofNat 128 9223372036854775807 = bvOfInt 128 Spec.i64MaxInt := by
    apply bv128_eq_of_toNat; decide
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.i64Val, hA, hB,
    hMinTr, hMaxTr, hMinC, hMaxC, trunc128_eq, evalCast_i64_to_i128, evalBinOp_i128_mul _ _ hA128 hB128,
    evalBinOp_i128_ge _ _ hP128 hMin128, evalBinOp_i128_le _ _ hP128 hMax128]
  refine ⟨fun hF => ⟨rfl, by simp [hF]⟩, fun hT => ⟨rfl, by simp [hT]⟩⟩

private theorem prove_checkedMulInBounds : Spec.checkedMulInBoundsSpec Captured.program := by
  intro a b lo hi hA hB hLo hHi
  let args := [Spec.i64Val a, Spec.i64Val b, Spec.i64Val lo, Spec.i64Val hi]
  have hValid : ValidEntryArgs Captured.body_5 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_i64 hA) (valid_args_cons (checkVal_i64 hB)
      (valid_args_cons (checkVal_i64 hLo) (valid_args_cons (checkVal_i64 hHi) rfl)))
  refine bodyReturns_of_symExecTree
    (name := "checked_mul_in_bounds") (defId := 5) (body := Captured.body_5) (fuel := 64)
    (symArgs := symArgsOf [(.i64, true), (.i64, true), (.i64, true), (.i64, true)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_5 64 _ = some _) ?_
  unfold Spec.isI64 at hA hB hLo hHi
  have hAB := i64Dec_bounds hA; have hBB := i64Dec_bounds hB
  have hLoB := i64Dec_bounds hLo; have hHiB := i64Dec_bounds hHi
  have hA128 := i64_bounds_in_i128 hAB.1 hAB.2
  have hB128 := i64_bounds_in_i128 hBB.1 hBB.2
  have hLo128 := i64_bounds_in_i128 hLoB.1 hLoB.2
  have hHi128 := i64_bounds_in_i128 hHiB.1 hHiB.2
  have hP128 := i64_mul_in_i128 hAB.1 hAB.2 hBB.1 hBB.2
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.i64Val, hA, hB, hLo, hHi,
    evalBinOp_i64_gt, evalCast_i64_to_i128,
    evalBinOp_i128_mul _ _ hA128 hB128,
    evalBinOp_i128_ge _ _ hP128 hLo128, evalBinOp_i128_le _ _ hP128 hHi128]
  refine ⟨fun hNotGt => ?_, fun hGt => ⟨rfl, ?_⟩⟩
  · have hLe : Spec.i64Dec lo ≤ Spec.i64Dec hi := by
      have : ¬ Spec.i64Dec hi < Spec.i64Dec lo := of_decide_eq_false hNotGt; omega
    refine ⟨fun hF => ⟨rfl, by simp [hLe, hF]⟩, fun hT => ⟨rfl, by simp [hLe, hT]⟩⟩
  · have hGt' : Spec.i64Dec hi < Spec.i64Dec lo := of_decide_eq_true hGt
    have hNotLe : ¬ Spec.i64Dec lo ≤ Spec.i64Dec hi := by omega
    simp [hNotLe]

private theorem prove_checkedAddInBounds : Spec.checkedAddInBoundsSpec Captured.program := by
  intro a b lo hi hA hB hLo hHi
  let args := [Spec.i64Val a, Spec.i64Val b, Spec.i64Val lo, Spec.i64Val hi]
  have hValid : ValidEntryArgs Captured.body_6 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_i64 hA) (valid_args_cons (checkVal_i64 hB)
      (valid_args_cons (checkVal_i64 hLo) (valid_args_cons (checkVal_i64 hHi) rfl)))
  refine bodyReturns_of_symExecTree
    (name := "checked_add_in_bounds") (defId := 6) (body := Captured.body_6) (fuel := 64)
    (symArgs := symArgsOf [(.i64, true), (.i64, true), (.i64, true), (.i64, true)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_6 64 _ = some _) ?_
  unfold Spec.isI64 at hA hB hLo hHi
  have hAB := i64Dec_bounds hA; have hBB := i64Dec_bounds hB
  have hLoB := i64Dec_bounds hLo; have hHiB := i64Dec_bounds hHi
  have hA128 := i64_bounds_in_i128 hAB.1 hAB.2
  have hB128 := i64_bounds_in_i128 hBB.1 hBB.2
  have hLo128 := i64_bounds_in_i128 hLoB.1 hLoB.2
  have hHi128 := i64_bounds_in_i128 hHiB.1 hHiB.2
  have hS128 := i64_add_in_i128 hAB.1 hAB.2 hBB.1 hBB.2
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.i64Val, hA, hB, hLo, hHi,
    evalBinOp_i64_gt, evalCast_i64_to_i128,
    evalBinOp_i128_add _ _ hA128 hB128,
    evalBinOp_i128_ge _ _ hS128 hLo128, evalBinOp_i128_le _ _ hS128 hHi128]
  refine ⟨fun hNotGt => ?_, fun hGt => ⟨rfl, ?_⟩⟩
  · have hLe : Spec.i64Dec lo ≤ Spec.i64Dec hi := by
      have : ¬ Spec.i64Dec hi < Spec.i64Dec lo := of_decide_eq_false hNotGt; omega
    refine ⟨fun hF => ⟨rfl, by simp [hLe, hF]⟩, fun hT => ⟨rfl, by simp [hLe, hT]⟩⟩
  · have hGt' : Spec.i64Dec hi < Spec.i64Dec lo := of_decide_eq_true hGt
    have hNotLe : ¬ Spec.i64Dec lo ≤ Spec.i64Dec hi := by omega
    simp [hNotLe]

private theorem prove_checkedSubInBounds : Spec.checkedSubInBoundsSpec Captured.program := by
  intro a b lo hi hA hB hLo hHi
  let args := [Spec.i64Val a, Spec.i64Val b, Spec.i64Val lo, Spec.i64Val hi]
  have hValid : ValidEntryArgs Captured.body_7 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_i64 hA) (valid_args_cons (checkVal_i64 hB)
      (valid_args_cons (checkVal_i64 hLo) (valid_args_cons (checkVal_i64 hHi) rfl)))
  refine bodyReturns_of_symExecTree
    (name := "checked_sub_in_bounds") (defId := 7) (body := Captured.body_7) (fuel := 64)
    (symArgs := symArgsOf [(.i64, true), (.i64, true), (.i64, true), (.i64, true)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_7 64 _ = some _) ?_
  unfold Spec.isI64 at hA hB hLo hHi
  have hAB := i64Dec_bounds hA; have hBB := i64Dec_bounds hB
  have hLoB := i64Dec_bounds hLo; have hHiB := i64Dec_bounds hHi
  have hA128 := i64_bounds_in_i128 hAB.1 hAB.2
  have hB128 := i64_bounds_in_i128 hBB.1 hBB.2
  have hLo128 := i64_bounds_in_i128 hLoB.1 hLoB.2
  have hHi128 := i64_bounds_in_i128 hHiB.1 hHiB.2
  have hD128 := i64_sub_in_i128 hAB.1 hAB.2 hBB.1 hBB.2
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.i64Val, hA, hB, hLo, hHi,
    evalBinOp_i64_gt, evalCast_i64_to_i128,
    evalBinOp_i128_sub _ _ hA128 hB128,
    evalBinOp_i128_ge _ _ hD128 hLo128, evalBinOp_i128_le _ _ hD128 hHi128]
  refine ⟨fun hNotGt => ?_, fun hGt => ⟨rfl, ?_⟩⟩
  · have hLe : Spec.i64Dec lo ≤ Spec.i64Dec hi := by
      have : ¬ Spec.i64Dec hi < Spec.i64Dec lo := of_decide_eq_false hNotGt; omega
    refine ⟨fun hF => ⟨rfl, by simp [hLe, hF]⟩, fun hT => ⟨rfl, by simp [hLe, hT]⟩⟩
  · have hGt' : Spec.i64Dec hi < Spec.i64Dec lo := of_decide_eq_true hGt
    have hNotLe : ¬ Spec.i64Dec lo ≤ Spec.i64Dec hi := by omega
    simp [hNotLe]

/-! ## Group 3: 4-Word `BitSet256` Frame Preservation & Set Algebra -/

private theorem or4_eq_zero_decide {x0 x1 x2 x3 : BitVec 128}
    (h0 : truncateBits .i64 x0 = x0) (h1 : truncateBits .i64 x1 = x1)
    (h2 : truncateBits .i64 x2 = x2) (h3 : truncateBits .i64 x3 = x3) :
    decide ((truncateBits .i64 (bvOr (truncateBits .i64 (bvOr (truncateBits .i64 (bvOr x0 x1)) x2)) x3)).toNat = 0) =
      (decide (x0.toNat = 0) && decide (x1.toNat = 0) && decide (x2.toNat = 0) && decide (x3.toNat = 0)) := by
  rw [decide_eq_and_decide (u64Or_eq_zero_iff (truncateBits_idem .i64 _) h3),
      decide_eq_and_decide (u64Or_eq_zero_iff (truncateBits_idem .i64 _) h2),
      decide_eq_and_decide (u64Or_eq_zero_iff h0 h1)]

private theorem or4_ne_zero_decide {x0 x1 x2 x3 : BitVec 128}
    (h0 : truncateBits .i64 x0 = x0) (h1 : truncateBits .i64 x1 = x1)
    (h2 : truncateBits .i64 x2 = x2) (h3 : truncateBits .i64 x3 = x3) :
    decide ((truncateBits .i64 (bvOr (truncateBits .i64 (bvOr (truncateBits .i64 (bvOr x0 x1)) x2)) x3)).toNat ≠ 0) =
      (decide (x0.toNat ≠ 0) || decide (x1.toNat ≠ 0) || decide (x2.toNat ≠ 0) || decide (x3.toNat ≠ 0)) := by
  have step : ∀ a b : BitVec 128, truncateBits .i64 a = a → truncateBits .i64 b = b →
      ((truncateBits .i64 (bvOr a b)).toNat ≠ 0 ↔ a.toNat ≠ 0 ∨ b.toNat ≠ 0) := by
    intro a b ha hb
    have hEq := u64Or_eq_zero_iff ha hb
    constructor
    · intro hne
      cases Nat.eq_zero_or_pos a.toNat with
      | inr hpos => exact Or.inl (by omega)
      | inl ha0 =>
        cases Nat.eq_zero_or_pos b.toNat with
        | inr hpos => exact Or.inr (by omega)
        | inl hb0 => exact False.elim (hne (hEq.mpr ⟨ha0, hb0⟩))
    · intro hor h0'
      have ⟨ha0, hb0⟩ := hEq.mp h0'
      cases hor with | inl h => exact h ha0 | inr h => exact h hb0
  rw [decide_eq_or_decide (step _ _ (truncateBits_idem .i64 _) h3),
      decide_eq_or_decide (step _ _ (truncateBits_idem .i64 _) h2),
      decide_eq_or_decide (step _ _ h0 h1)]

private theorem prove_bitset256IsEmpty : Spec.bitset256IsEmptySpec Captured.program := by
  intro w0 w1 w2 w3 h0 h1 h2 h3
  let args := [Spec.u64Val w0, Spec.u64Val w1, Spec.u64Val w2, Spec.u64Val w3]
  have hValid : ValidEntryArgs Captured.body_8 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 h0) (valid_args_cons (checkVal_u64 h1)
      (valid_args_cons (checkVal_u64 h2) (valid_args_cons (checkVal_u64 h3) rfl)))
  refine bodyReturns_of_symExecTree
    (name := "bitset256_is_empty") (defId := 8) (body := Captured.body_8) (fuel := 32)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_8 32 _ = some _) ?_
  unfold Spec.isU64 at h0 h1 h2 h3
  dsimp only [SymTreeHolds]
  refine ⟨rfl, ?_⟩
  simp only [SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq, truncateBitsComp_eq,
    envList, args, Spec.u64Val, h0, h1, h2, h3, trunc64_0, evalBinOp_u64_bitOr, trunc_u64Or,
    evalBinOp_u64_eq0 (truncateBits_idem .i64 _), or4_eq_zero_decide h0 h1 h2 h3]

private theorem prove_bitset256Contains : Spec.bitset256ContainsSpec Captured.program := by
  intro w0 w1 w2 w3 idx h0 h1 h2 h3 hIdx
  let args := [Spec.u64Val w0, Spec.u64Val w1, Spec.u64Val w2, Spec.u64Val w3, Spec.u32Val idx]
  have hValid : ValidEntryArgs Captured.body_9 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 h0) (valid_args_cons (checkVal_u64 h1)
      (valid_args_cons (checkVal_u64 h2) (valid_args_cons (checkVal_u64 h3)
        (valid_args_cons (checkVal_u32 hIdx) rfl))))
  refine bodyReturns_of_symExecTree
    (name := "bitset256_contains") (defId := 9) (body := Captured.body_9) (fuel := 64)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false), (.i32, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_9 64 _ = some _) ?_
  unfold Spec.isU64 at h0 h1 h2 h3; unfold Spec.isU32 at hIdx
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    truncateBitsComp_eq, envList, args, Spec.u64Val, Spec.u32Val, h0, h1, h2, h3, hIdx,
    trunc32_64, trunc32_128, trunc32_192, trunc32_256, trunc64_0, trunc64_1,
    evalBinOp_u32_lt_nat hIdx (by decide : 64 < Nat.pow 2 32),
    evalBinOp_u32_lt_nat hIdx (by decide : 128 < Nat.pow 2 32),
    evalBinOp_u32_lt_nat hIdx (by decide : 192 < Nat.pow 2 32),
    evalBinOp_u32_lt_nat hIdx (by decide : 256 < Nat.pow 2 32)]
  refine ⟨fun hGe64 => ?_, fun hLt64 => ⟨rfl, ?_⟩⟩
  · refine ⟨fun hGe128 => ?_, fun hLt128 => ⟨rfl, ?_⟩⟩
    · refine ⟨fun hGe192 => ?_, fun hLt192 => ⟨rfl, ?_⟩⟩
      · refine ⟨fun hGe256 => ⟨rfl, by simp [hGe64, hGe128, hGe192, hGe256]⟩,
                fun hLt256 => ⟨rfl, ?_⟩⟩
        have hGe' : 192 ≤ idx.toNat := by have := of_decide_eq_false hGe192; omega
        have hLt' : idx.toNat < 256 := of_decide_eq_true hLt256
        rw [evalBinOp_u32_sub_nat hIdx hGe']
        dsimp only
        have hSubDec : decodeScalar ⟨.i32, false, BitVec.ofNat 128 (idx.toNat - 192)⟩ =
            Int.ofNat (idx.toNat - 192) := by
          have hSubLt : idx.toNat - 192 < Nat.pow 2 32 := Nat.lt_trans (by omega : idx.toNat - 192 < 64) (by decide)
          have hSub128 : idx.toNat - 192 < Nat.pow 2 128 := Nat.lt_trans hSubLt (by decide)
          rw [decodeScalar_unsigned_of_lt (w := .i32) (by rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hSub128]; exact hSubLt),
              bv128_toNat_ofNat, Nat.mod_eq_of_lt hSub128]
        rw [evalBinOp_u64_shr_nat_raw h3 hSubDec (by omega)]
        dsimp only
        rw [evalBinOp_u64_bitAnd, truncateBits_idem, trunc64_1]
        dsimp only
        rw [evalBinOp_u64_ne0 (trunc_u64And _ _)]
        simp only [hGe64, hGe128, hGe192, hLt256, ↓reduceIte, Bool.false_eq_true]
        congr 1
        rw [decide_eq_of_iff (u64_shr_testBit h3 (by omega))]
        cases Nat.testBit w3.toNat (idx.toNat - 192) <;> rfl
      · have hGe' : 128 ≤ idx.toNat := by have := of_decide_eq_false hGe128; omega
        have hLt' : idx.toNat < 192 := of_decide_eq_true hLt192
        rw [evalBinOp_u32_sub_nat hIdx hGe']
        dsimp only
        have hSubDec : decodeScalar ⟨.i32, false, BitVec.ofNat 128 (idx.toNat - 128)⟩ =
            Int.ofNat (idx.toNat - 128) := by
          have hSubLt : idx.toNat - 128 < Nat.pow 2 32 := Nat.lt_trans (by omega : idx.toNat - 128 < 64) (by decide)
          have hSub128 : idx.toNat - 128 < Nat.pow 2 128 := Nat.lt_trans hSubLt (by decide)
          rw [decodeScalar_unsigned_of_lt (w := .i32) (by rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hSub128]; exact hSubLt),
              bv128_toNat_ofNat, Nat.mod_eq_of_lt hSub128]
        rw [evalBinOp_u64_shr_nat_raw h2 hSubDec (by omega)]
        dsimp only
        rw [evalBinOp_u64_bitAnd, truncateBits_idem, trunc64_1]
        dsimp only
        rw [evalBinOp_u64_ne0 (trunc_u64And _ _)]
        simp only [hGe64, hGe128, hLt192, ↓reduceIte, Bool.false_eq_true]
        congr 1
        rw [decide_eq_of_iff (u64_shr_testBit h2 (by omega))]
        cases Nat.testBit w2.toNat (idx.toNat - 128) <;> rfl
    · have hGe' : 64 ≤ idx.toNat := by have := of_decide_eq_false hGe64; omega
      have hLt' : idx.toNat < 128 := of_decide_eq_true hLt128
      rw [evalBinOp_u32_sub_nat hIdx hGe']
      dsimp only
      have hSubDec : decodeScalar ⟨.i32, false, BitVec.ofNat 128 (idx.toNat - 64)⟩ =
          Int.ofNat (idx.toNat - 64) := by
        have hSubLt : idx.toNat - 64 < Nat.pow 2 32 := Nat.lt_trans (by omega : idx.toNat - 64 < 64) (by decide)
        have hSub128 : idx.toNat - 64 < Nat.pow 2 128 := Nat.lt_trans hSubLt (by decide)
        rw [decodeScalar_unsigned_of_lt (w := .i32) (by rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt hSub128]; exact hSubLt),
            bv128_toNat_ofNat, Nat.mod_eq_of_lt hSub128]
      rw [evalBinOp_u64_shr_nat_raw h1 hSubDec (by omega)]
      dsimp only
      rw [evalBinOp_u64_bitAnd, truncateBits_idem, trunc64_1]
      dsimp only
      rw [evalBinOp_u64_ne0 (trunc_u64And _ _)]
      simp only [hGe64, hLt128, ↓reduceIte, Bool.false_eq_true]
      congr 1
      rw [decide_eq_of_iff (u64_shr_testBit h1 (by omega))]
      cases Nat.testBit w1.toNat (idx.toNat - 64) <;> rfl
  · have hLt' : idx.toNat < 64 := of_decide_eq_true hLt64
    rw [evalBinOp_u64_shr_nat_raw h0 (decodeScalar_unsigned_of_lt (toNat_lt_u32 hIdx)) hLt']
    dsimp only
    rw [evalBinOp_u64_bitAnd, truncateBits_idem, trunc64_1]
    dsimp only
    rw [evalBinOp_u64_ne0 (trunc_u64And _ _)]
    simp only [hLt64, ↓reduceIte]
    congr 1
    rw [decide_eq_of_iff (u64_shr_testBit h0 hLt')]
    cases Nat.testBit w0.toNat idx.toNat <;> rfl

private theorem prove_bitset256Subset : Spec.bitset256SubsetSpec Captured.program := by
  intro a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  let args := [Spec.u64Val a0, Spec.u64Val a1, Spec.u64Val a2, Spec.u64Val a3,
               Spec.u64Val b0, Spec.u64Val b1, Spec.u64Val b2, Spec.u64Val b3]
  have hValid : ValidEntryArgs Captured.body_10 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 ha0) (valid_args_cons (checkVal_u64 ha1)
      (valid_args_cons (checkVal_u64 ha2) (valid_args_cons (checkVal_u64 ha3)
      (valid_args_cons (checkVal_u64 hb0) (valid_args_cons (checkVal_u64 hb1)
      (valid_args_cons (checkVal_u64 hb2) (valid_args_cons (checkVal_u64 hb3) rfl)))))))
  refine bodyReturns_of_symExecTree
    (name := "bitset256_subset") (defId := 10) (body := Captured.body_10) (fuel := 64)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false),
                           (.i64, false), (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_10 64 _ = some _) ?_
  unfold Spec.isU64 at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  dsimp only [SymTreeHolds]
  refine ⟨rfl, ?_⟩
  simp only [SymVal.eval, SymBool.eval, SymScalar.eval, evalUnOpComp_eq, evalBinOpComp_eq,
    truncateBitsComp_eq, envList, args, Spec.u64Val, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3,
    trunc64_0, evalUnOp_u64_not, evalBinOp_u64_bitAnd, evalBinOp_u64_bitOr,
    trunc_u64Not, trunc_u64And, trunc_u64Or,
    evalBinOp_u64_eq0 (truncateBits_idem .i64 _),
    or4_eq_zero_decide (trunc_u64And a0 (Spec.u64Not b0)) (trunc_u64And a1 (Spec.u64Not b1))
      (trunc_u64And a2 (Spec.u64Not b2)) (trunc_u64And a3 (Spec.u64Not b3))]

private theorem prove_bitset256Intersects : Spec.bitset256IntersectsSpec Captured.program := by
  intro a0 a1 a2 a3 b0 b1 b2 b3 ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  let args := [Spec.u64Val a0, Spec.u64Val a1, Spec.u64Val a2, Spec.u64Val a3,
               Spec.u64Val b0, Spec.u64Val b1, Spec.u64Val b2, Spec.u64Val b3]
  have hValid : ValidEntryArgs Captured.body_11 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 ha0) (valid_args_cons (checkVal_u64 ha1)
      (valid_args_cons (checkVal_u64 ha2) (valid_args_cons (checkVal_u64 ha3)
      (valid_args_cons (checkVal_u64 hb0) (valid_args_cons (checkVal_u64 hb1)
      (valid_args_cons (checkVal_u64 hb2) (valid_args_cons (checkVal_u64 hb3) rfl)))))))
  refine bodyReturns_of_symExecTree
    (name := "bitset256_intersects") (defId := 11) (body := Captured.body_11) (fuel := 64)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false),
                           (.i64, false), (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_11 64 _ = some _) ?_
  unfold Spec.isU64 at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  dsimp only [SymTreeHolds]
  refine ⟨rfl, ?_⟩
  simp only [SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq, truncateBitsComp_eq,
    envList, args, Spec.u64Val, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3,
    trunc64_0, evalBinOp_u64_bitAnd, evalBinOp_u64_bitOr, trunc_u64And, trunc_u64Or,
    evalBinOp_u64_ne0 (truncateBits_idem .i64 _),
    or4_ne_zero_decide (trunc_u64And a0 b0) (trunc_u64And a1 b1)
      (trunc_u64And a2 b2) (trunc_u64And a3 b3)]

private theorem prove_bitset256FramePreserved : Spec.bitset256FramePreservedSpec Captured.program := by
  intro p0 p1 p2 p3 q0 q1 q2 q3 m0 m1 m2 m3 hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 hm0 hm1 hm2 hm3
  let args := [Spec.u64Val p0, Spec.u64Val p1, Spec.u64Val p2, Spec.u64Val p3,
               Spec.u64Val q0, Spec.u64Val q1, Spec.u64Val q2, Spec.u64Val q3,
               Spec.u64Val m0, Spec.u64Val m1, Spec.u64Val m2, Spec.u64Val m3]
  have hValid : ValidEntryArgs Captured.body_12 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 hp0) (valid_args_cons (checkVal_u64 hp1)
      (valid_args_cons (checkVal_u64 hp2) (valid_args_cons (checkVal_u64 hp3)
      (valid_args_cons (checkVal_u64 hq0) (valid_args_cons (checkVal_u64 hq1)
      (valid_args_cons (checkVal_u64 hq2) (valid_args_cons (checkVal_u64 hq3)
      (valid_args_cons (checkVal_u64 hm0) (valid_args_cons (checkVal_u64 hm1)
      (valid_args_cons (checkVal_u64 hm2) (valid_args_cons (checkVal_u64 hm3) rfl)))))))))))
  refine bodyReturns_of_symExecTree
    (name := "bitset256_frame_preserved") (defId := 12) (body := Captured.body_12) (fuel := 128)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false),
                           (.i64, false), (.i64, false), (.i64, false), (.i64, false),
                           (.i64, false), (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_12 128 _ = some _) ?_
  unfold Spec.isU64 at hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 hm0 hm1 hm2 hm3
  dsimp only [SymTreeHolds]
  refine ⟨rfl, ?_⟩
  simp only [SymVal.eval, SymBool.eval, SymScalar.eval, evalUnOpComp_eq, evalBinOpComp_eq,
    truncateBitsComp_eq, envList, args, Spec.u64Val,
    hp0, hp1, hp2, hp3, hq0, hq1, hq2, hq3, hm0, hm1, hm2, hm3,
    trunc64_0, evalUnOp_u64_not, evalBinOp_u64_bitXor, evalBinOp_u64_bitAnd, evalBinOp_u64_bitOr,
    trunc_u64Not, trunc_u64Xor, trunc_u64And, trunc_u64Or,
    evalBinOp_u64_eq0 (truncateBits_idem .i64 _),
    or4_eq_zero_decide
      (trunc_u64And (Spec.u64Xor p0 q0) (Spec.u64Not m0))
      (trunc_u64And (Spec.u64Xor p1 q1) (Spec.u64Not m1))
      (trunc_u64And (Spec.u64Xor p2 q2) (Spec.u64Not m2))
      (trunc_u64And (Spec.u64Xor p3 q3) (Spec.u64Not m3))]

/-! ## Group 4: Exact Overflow-Free `u64` Rational & Unit-Interval Verdicts -/

private theorem prove_ratU64InUnit : Spec.ratU64InUnitSpec Captured.program := by
  intro num den hN hD
  let args := [Spec.u64Val num, Spec.u64Val den]
  have hValid : ValidEntryArgs Captured.body_13 args := by
    unfold ValidEntryArgs; exact valid_args_cons (checkVal_u64 hN) (valid_args_cons (checkVal_u64 hD) rfl)
  refine bodyReturns_of_symExecTree
    (name := "rat_u64_in_unit") (defId := 13) (body := Captured.body_13) (fuel := 32)
    (symArgs := symArgsOf [(.i64, false), (.i64, false)] 0) (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_13 32 _ = some _) ?_
  unfold Spec.isU64 at hN hD
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    truncateBitsComp_eq, envList, args, Spec.u64Val, hN, hD, trunc64_0,
    evalBinOp_u64_ne0 hD, evalBinOp_u64_le hN hD]
  refine ⟨fun hF => ⟨rfl, by simp [hF]⟩, fun hT => ⟨rfl, by simp [hT]⟩⟩

private theorem prove_ratU64Le : Spec.ratU64LeSpec Captured.program := by
  intro n1 d1 n2 d2 hn1 hd1 hn2 hd2
  let args := [Spec.u64Val n1, Spec.u64Val d1, Spec.u64Val n2, Spec.u64Val d2]
  have hValid : ValidEntryArgs Captured.body_14 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 hn1) (valid_args_cons (checkVal_u64 hd1)
      (valid_args_cons (checkVal_u64 hn2) (valid_args_cons (checkVal_u64 hd2) rfl)))
  refine bodyReturns_of_symExecTree
    (name := "rat_u64_le") (defId := 14) (body := Captured.body_14) (fuel := 64)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_14 64 _ = some _) ?_
  unfold Spec.isU64 at hn1 hd1 hn2 hd2
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.u64Val,
    hn1, hd1, hn2, hd2, trunc64_0,
    evalBinOp_u64_eq0 hd1, evalBinOp_u64_eq0 hd2,
    evalCast_u64_to_u128 hn1, evalCast_u64_to_u128 hd1,
    evalCast_u64_to_u128 hn2, evalCast_u64_to_u128 hd2,
    evalBinOp_u128_mul hn1 hd2, evalBinOp_u128_mul hn2 hd1,
    evalBinOp_u128_le (u64_mul_lt_u128 hn1 hd2) (u64_mul_lt_u128 hn2 hd1)]
  refine ⟨fun hD1Ne => ⟨fun hD2Ne => ⟨rfl, ?_⟩, fun hD2Eq => ⟨rfl, ?_⟩⟩, fun hD1Eq => ⟨rfl, ?_⟩⟩
  · have h1 : d1.toNat ≠ 0 := of_decide_eq_false hD1Ne
    have h2 : d2.toNat ≠ 0 := of_decide_eq_false hD2Ne
    simp [h1, h2]
  · have h2 : d2.toNat = 0 := of_decide_eq_true hD2Eq
    simp [h2]
  · have h1 : d1.toNat = 0 := of_decide_eq_true hD1Eq
    simp [h1]

private theorem prove_ratU64Lt : Spec.ratU64LtSpec Captured.program := by
  intro n1 d1 n2 d2 hn1 hd1 hn2 hd2
  let args := [Spec.u64Val n1, Spec.u64Val d1, Spec.u64Val n2, Spec.u64Val d2]
  have hValid : ValidEntryArgs Captured.body_15 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 hn1) (valid_args_cons (checkVal_u64 hd1)
      (valid_args_cons (checkVal_u64 hn2) (valid_args_cons (checkVal_u64 hd2) rfl)))
  refine bodyReturns_of_symExecTree
    (name := "rat_u64_lt") (defId := 15) (body := Captured.body_15) (fuel := 64)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_15 64 _ = some _) ?_
  unfold Spec.isU64 at hn1 hd1 hn2 hd2
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.u64Val,
    hn1, hd1, hn2, hd2, trunc64_0,
    evalBinOp_u64_eq0 hd1, evalBinOp_u64_eq0 hd2,
    evalCast_u64_to_u128 hn1, evalCast_u64_to_u128 hd1,
    evalCast_u64_to_u128 hn2, evalCast_u64_to_u128 hd2,
    evalBinOp_u128_mul hn1 hd2, evalBinOp_u128_mul hn2 hd1,
    evalBinOp_u128_lt (u64_mul_lt_u128 hn1 hd2) (u64_mul_lt_u128 hn2 hd1)]
  refine ⟨fun hD1Ne => ⟨fun hD2Ne => ⟨rfl, ?_⟩, fun hD2Eq => ⟨rfl, ?_⟩⟩, fun hD1Eq => ⟨rfl, ?_⟩⟩
  · have h1 : d1.toNat ≠ 0 := of_decide_eq_false hD1Ne
    have h2 : d2.toNat ≠ 0 := of_decide_eq_false hD2Ne
    simp [h1, h2]
  · have h2 : d2.toNat = 0 := of_decide_eq_true hD2Eq
    simp [h2]
  · have h1 : d1.toNat = 0 := of_decide_eq_true hD1Eq
    simp [h1]

private theorem prove_ratU64Eq : Spec.ratU64EqSpec Captured.program := by
  intro n1 d1 n2 d2 hn1 hd1 hn2 hd2
  let args := [Spec.u64Val n1, Spec.u64Val d1, Spec.u64Val n2, Spec.u64Val d2]
  have hValid : ValidEntryArgs Captured.body_16 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 hn1) (valid_args_cons (checkVal_u64 hd1)
      (valid_args_cons (checkVal_u64 hn2) (valid_args_cons (checkVal_u64 hd2) rfl)))
  refine bodyReturns_of_symExecTree
    (name := "rat_u64_eq") (defId := 16) (body := Captured.body_16) (fuel := 64)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_16 64 _ = some _) ?_
  unfold Spec.isU64 at hn1 hd1 hn2 hd2
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.u64Val,
    hn1, hd1, hn2, hd2, trunc64_0,
    evalBinOp_u64_eq0 hd1, evalBinOp_u64_eq0 hd2,
    evalCast_u64_to_u128 hn1, evalCast_u64_to_u128 hd1,
    evalCast_u64_to_u128 hn2, evalCast_u64_to_u128 hd2,
    evalBinOp_u128_mul hn1 hd2, evalBinOp_u128_mul hn2 hd1,
    evalBinOp_u128_eq (u64_mul_lt_u128 hn1 hd2) (u64_mul_lt_u128 hn2 hd1)]
  refine ⟨fun hD1Ne => ⟨fun hD2Ne => ⟨rfl, ?_⟩, fun hD2Eq => ⟨rfl, ?_⟩⟩, fun hD1Eq => ⟨rfl, ?_⟩⟩
  · have h1 : d1.toNat ≠ 0 := of_decide_eq_false hD1Ne
    have h2 : d2.toNat ≠ 0 := of_decide_eq_false hD2Ne
    simp [h1, h2]
  · have h2 : d2.toNat = 0 := of_decide_eq_true hD2Eq
    simp [h2]
  · have h1 : d1.toNat = 0 := of_decide_eq_true hD1Eq
    simp [h1]

private theorem prove_ratIntervalValidU64 : Spec.ratIntervalValidU64Spec Captured.program := by
  intro loN loD hiN hiD hln hld hhn hhd
  let args := [Spec.u64Val loN, Spec.u64Val loD, Spec.u64Val hiN, Spec.u64Val hiD]
  have hValid : ValidEntryArgs Captured.body_17 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 hln) (valid_args_cons (checkVal_u64 hld)
      (valid_args_cons (checkVal_u64 hhn) (valid_args_cons (checkVal_u64 hhd) rfl)))
  refine bodyReturns_of_symExecTree
    (name := "rat_interval_valid_u64") (defId := 17) (body := Captured.body_17) (fuel := 128)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_17 128 _ = some _) ?_
  unfold Spec.isU64 at hln hld hhn hhd
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.u64Val,
    hln, hld, hhn, hhd, trunc64_0,
    evalBinOp_u64_eq0 hld, evalBinOp_u64_eq0 hhd,
    evalBinOp_u64_le hln hld, evalBinOp_u64_le hhn hhd,
    evalCast_u64_to_u128 hln, evalCast_u64_to_u128 hld,
    evalCast_u64_to_u128 hhn, evalCast_u64_to_u128 hhd,
    evalBinOp_u128_mul hln hhd, evalBinOp_u128_mul hhn hld,
    evalBinOp_u128_le (u64_mul_lt_u128 hln hhd) (u64_mul_lt_u128 hhn hld)]
  refine ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => ⟨rfl, ?_⟩, fun h3 => ⟨fun h4 => ⟨rfl, ?_⟩, fun h4 => ⟨rfl, ?_⟩⟩⟩,
                     fun h2 => ⟨rfl, ?_⟩⟩,
          fun h1 => ⟨rfl, ?_⟩⟩
  · have hd1 : loD.toNat ≠ 0 := of_decide_eq_false h1
    have hd2 : hiD.toNat ≠ 0 := of_decide_eq_false h2
    simp [hd1, hd2, h3]
  · have hd1 : loD.toNat ≠ 0 := of_decide_eq_false h1
    have hd2 : hiD.toNat ≠ 0 := of_decide_eq_false h2
    simp [hd1, hd2, h3, h4]
  · have hd1 : loD.toNat ≠ 0 := of_decide_eq_false h1
    have hd2 : hiD.toNat ≠ 0 := of_decide_eq_false h2
    simp [hd1, hd2, h3, h4]
  · have hd2 : hiD.toNat = 0 := of_decide_eq_true h2
    simp [hd2]
  · have hd1 : loD.toNat = 0 := of_decide_eq_true h1
    simp [hd1]

private theorem ratGe_invalid_zero {loN loD hiN hiD tN tD : Nat}
    (h : loD = 0 ∨ hiD = 0 ∨ tD = 0) :
    Spec.ratIntervalGeVerdictMath loN loD hiN hiD tN tD = 0 := by
  unfold Spec.ratIntervalGeVerdictMath; simp [h]

private theorem ratGe_invalid_range {loN loD hiN hiD tN tD : Nat}
    (h : loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) :
    Spec.ratIntervalGeVerdictMath loN loD hiN hiD tN tD = 0 := by
  unfold Spec.ratIntervalGeVerdictMath
  cases hc : decide (loD = 0 ∨ hiD = 0 ∨ tD = 0) <;> simp [hc, h]

private theorem ratGe_pass {loN loD hiN hiD tN tD : Nat}
    (h1 : loD ≠ 0) (h2 : hiD ≠ 0) (h3 : tD ≠ 0)
    (h4 : loN ≤ loD) (h5 : hiN ≤ hiD) (h6 : loN * hiD ≤ hiN * loD)
    (h7 : tN * loD ≤ loN * tD) :
    Spec.ratIntervalGeVerdictMath loN loD hiN hiD tN tD = 1 := by
  unfold Spec.ratIntervalGeVerdictMath
  have c1 : ¬ (loD = 0 ∨ hiD = 0 ∨ tD = 0) := by omega
  have c2 : ¬ (loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) := by omega
  simp [c1, c2, h7]

private theorem ratGe_fail {loN loD hiN hiD tN tD : Nat}
    (h1 : loD ≠ 0) (h2 : hiD ≠ 0) (h3 : tD ≠ 0)
    (h4 : loN ≤ loD) (h5 : hiN ≤ hiD) (h6 : loN * hiD ≤ hiN * loD)
    (h7 : ¬ tN * loD ≤ loN * tD) (h8 : hiN * tD < tN * hiD) :
    Spec.ratIntervalGeVerdictMath loN loD hiN hiD tN tD = 2 := by
  unfold Spec.ratIntervalGeVerdictMath
  have c1 : ¬ (loD = 0 ∨ hiD = 0 ∨ tD = 0) := by omega
  have c2 : ¬ (loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) := by omega
  simp [c1, c2, h7, h8]

private theorem ratGe_inc {loN loD hiN hiD tN tD : Nat}
    (h1 : loD ≠ 0) (h2 : hiD ≠ 0) (h3 : tD ≠ 0)
    (h4 : loN ≤ loD) (h5 : hiN ≤ hiD) (h6 : loN * hiD ≤ hiN * loD)
    (h7 : ¬ tN * loD ≤ loN * tD) (h8 : ¬ hiN * tD < tN * hiD) :
    Spec.ratIntervalGeVerdictMath loN loD hiN hiD tN tD = 3 := by
  unfold Spec.ratIntervalGeVerdictMath
  have c1 : ¬ (loD = 0 ∨ hiD = 0 ∨ tD = 0) := by omega
  have c2 : ¬ (loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) := by omega
  simp [c1, c2, h7, h8]

private theorem ratLe_invalid_zero {loN loD hiN hiD tN tD : Nat}
    (h : loD = 0 ∨ hiD = 0 ∨ tD = 0) :
    Spec.ratIntervalLeVerdictMath loN loD hiN hiD tN tD = 0 := by
  unfold Spec.ratIntervalLeVerdictMath; simp [h]

private theorem ratLe_invalid_range {loN loD hiN hiD tN tD : Nat}
    (h : loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) :
    Spec.ratIntervalLeVerdictMath loN loD hiN hiD tN tD = 0 := by
  unfold Spec.ratIntervalLeVerdictMath
  cases hc : decide (loD = 0 ∨ hiD = 0 ∨ tD = 0) <;> simp [hc, h]

private theorem ratLe_pass {loN loD hiN hiD tN tD : Nat}
    (h1 : loD ≠ 0) (h2 : hiD ≠ 0) (h3 : tD ≠ 0)
    (h4 : loN ≤ loD) (h5 : hiN ≤ hiD) (h6 : loN * hiD ≤ hiN * loD)
    (h7 : hiN * tD ≤ tN * hiD) :
    Spec.ratIntervalLeVerdictMath loN loD hiN hiD tN tD = 1 := by
  unfold Spec.ratIntervalLeVerdictMath
  have c1 : ¬ (loD = 0 ∨ hiD = 0 ∨ tD = 0) := by omega
  have c2 : ¬ (loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) := by omega
  simp [c1, c2, h7]

private theorem ratLe_fail {loN loD hiN hiD tN tD : Nat}
    (h1 : loD ≠ 0) (h2 : hiD ≠ 0) (h3 : tD ≠ 0)
    (h4 : loN ≤ loD) (h5 : hiN ≤ hiD) (h6 : loN * hiD ≤ hiN * loD)
    (h7 : ¬ hiN * tD ≤ tN * hiD) (h8 : tN * loD < loN * tD) :
    Spec.ratIntervalLeVerdictMath loN loD hiN hiD tN tD = 2 := by
  unfold Spec.ratIntervalLeVerdictMath
  have c1 : ¬ (loD = 0 ∨ hiD = 0 ∨ tD = 0) := by omega
  have c2 : ¬ (loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) := by omega
  simp [c1, c2, h7, h8]

private theorem ratLe_inc {loN loD hiN hiD tN tD : Nat}
    (h1 : loD ≠ 0) (h2 : hiD ≠ 0) (h3 : tD ≠ 0)
    (h4 : loN ≤ loD) (h5 : hiN ≤ hiD) (h6 : loN * hiD ≤ hiN * loD)
    (h7 : ¬ hiN * tD ≤ tN * hiD) (h8 : ¬ tN * loD < loN * tD) :
    Spec.ratIntervalLeVerdictMath loN loD hiN hiD tN tD = 3 := by
  unfold Spec.ratIntervalLeVerdictMath
  have c1 : ¬ (loD = 0 ∨ hiD = 0 ∨ tD = 0) := by omega
  have c2 : ¬ (loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) := by omega
  simp [c1, c2, h7, h8]

private theorem prove_ratIntervalGeVerdictU64 : Spec.ratIntervalGeVerdictU64Spec Captured.program := by
  intro loN loD hiN hiD tN tD hln hld hhn hhd htn htd
  let args := [Spec.u64Val loN, Spec.u64Val loD, Spec.u64Val hiN, Spec.u64Val hiD,
               Spec.u64Val tN, Spec.u64Val tD]
  have hValid : ValidEntryArgs Captured.body_18 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 hln) (valid_args_cons (checkVal_u64 hld)
      (valid_args_cons (checkVal_u64 hhn) (valid_args_cons (checkVal_u64 hhd)
      (valid_args_cons (checkVal_u64 htn) (valid_args_cons (checkVal_u64 htd) rfl)))))
  refine bodyReturns_of_symExecTree
    (name := "rat_interval_ge_verdict_u64") (defId := 18) (body := Captured.body_18) (fuel := 256)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false),
                           (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_18 256 _ = some _) ?_
  unfold Spec.isU64 at hln hld hhn hhd htn htd
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.u64Val, Spec.u32Val,
    hln, hld, hhn, hhd, htn, htd, trunc64_0, trunc32_0, trunc32_1, trunc32_2, trunc32_3,
    evalBinOp_u64_eq0 hld, evalBinOp_u64_eq0 hhd, evalBinOp_u64_eq0 htd,
    evalBinOp_u64_gt hln hld, evalBinOp_u64_gt hhn hhd,
    evalCast_u64_to_u128 hln, evalCast_u64_to_u128 hld,
    evalCast_u64_to_u128 hhn, evalCast_u64_to_u128 hhd,
    evalCast_u64_to_u128 htn, evalCast_u64_to_u128 htd,
    evalBinOp_u128_mul hln hhd, evalBinOp_u128_mul hhn hld,
    evalBinOp_u128_mul htn hld, evalBinOp_u128_mul hln htd,
    evalBinOp_u128_mul hhn htd, evalBinOp_u128_mul htn hhd,
    evalBinOp_u128_gt (u64_mul_lt_u128 hln hhd) (u64_mul_lt_u128 hhn hld),
    evalBinOp_u128_le (u64_mul_lt_u128 htn hld) (u64_mul_lt_u128 hln htd),
    evalBinOp_u128_lt (u64_mul_lt_u128 hhn htd) (u64_mul_lt_u128 htn hhd)]
  refine ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => ⟨fun h4 => ⟨fun h5 => ⟨fun h6 => ⟨fun h7 => ⟨fun h8 => ⟨rfl, ?_⟩, fun h8 => ⟨rfl, ?_⟩⟩, fun h7 => ⟨rfl, ?_⟩⟩, fun h6 => ⟨rfl, ?_⟩⟩, fun h5 => ⟨rfl, ?_⟩⟩, fun h4 => ⟨rfl, ?_⟩⟩, fun h3 => ⟨rfl, ?_⟩⟩, fun h2 => ⟨rfl, ?_⟩⟩, fun h1 => ⟨rfl, ?_⟩⟩
  · rw [ratGe_inc (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3)
      (Nat.le_of_not_lt (of_decide_eq_false h4)) (Nat.le_of_not_lt (of_decide_eq_false h5))
      (Nat.le_of_not_lt (of_decide_eq_false h6)) (of_decide_eq_false h7) (of_decide_eq_false h8)]
  · rw [ratGe_fail (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3)
      (Nat.le_of_not_lt (of_decide_eq_false h4)) (Nat.le_of_not_lt (of_decide_eq_false h5))
      (Nat.le_of_not_lt (of_decide_eq_false h6)) (of_decide_eq_false h7) (of_decide_eq_true h8)]
  · rw [ratGe_pass (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3)
      (Nat.le_of_not_lt (of_decide_eq_false h4)) (Nat.le_of_not_lt (of_decide_eq_false h5))
      (Nat.le_of_not_lt (of_decide_eq_false h6)) (of_decide_eq_true h7)]
  · rw [ratGe_invalid_range (Or.inr (Or.inr (of_decide_eq_true h6)))]
  · rw [ratGe_invalid_range (Or.inr (Or.inl (of_decide_eq_true h5)))]
  · rw [ratGe_invalid_range (Or.inl (of_decide_eq_true h4))]
  · rw [ratGe_invalid_zero (Or.inr (Or.inr (of_decide_eq_true h3)))]
  · rw [ratGe_invalid_zero (Or.inr (Or.inl (of_decide_eq_true h2)))]
  · rw [ratGe_invalid_zero (Or.inl (of_decide_eq_true h1))]

private theorem prove_ratIntervalLeVerdictU64 : Spec.ratIntervalLeVerdictU64Spec Captured.program := by
  intro loN loD hiN hiD tN tD hln hld hhn hhd htn htd
  let args := [Spec.u64Val loN, Spec.u64Val loD, Spec.u64Val hiN, Spec.u64Val hiD,
               Spec.u64Val tN, Spec.u64Val tD]
  have hValid : ValidEntryArgs Captured.body_19 args := by
    unfold ValidEntryArgs
    exact valid_args_cons (checkVal_u64 hln) (valid_args_cons (checkVal_u64 hld)
      (valid_args_cons (checkVal_u64 hhn) (valid_args_cons (checkVal_u64 hhd)
      (valid_args_cons (checkVal_u64 htn) (valid_args_cons (checkVal_u64 htd) rfl)))))
  refine bodyReturns_of_symExecTree
    (name := "rat_interval_le_verdict_u64") (defId := 19) (body := Captured.body_19) (fuel := 256)
    (symArgs := symArgsOf [(.i64, false), (.i64, false), (.i64, false),
                           (.i64, false), (.i64, false), (.i64, false)] 0)
    (env := envList args)
    rfl rfl rfl rfl (eval_symArgs_of_valid hValid) hValid
    (rfl : symExecTree Captured.body_19 256 _ = some _) ?_
  unfold Spec.isU64 at hln hld hhn hhd htn htd
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
    evalIntToIntCastComp_eq, truncateBitsComp_eq, envList, args, Spec.u64Val, Spec.u32Val,
    hln, hld, hhn, hhd, htn, htd, trunc64_0, trunc32_0, trunc32_1, trunc32_2, trunc32_3,
    evalBinOp_u64_eq0 hld, evalBinOp_u64_eq0 hhd, evalBinOp_u64_eq0 htd,
    evalBinOp_u64_gt hln hld, evalBinOp_u64_gt hhn hhd,
    evalCast_u64_to_u128 hln, evalCast_u64_to_u128 hld,
    evalCast_u64_to_u128 hhn, evalCast_u64_to_u128 hhd,
    evalCast_u64_to_u128 htn, evalCast_u64_to_u128 htd,
    evalBinOp_u128_mul hln hhd, evalBinOp_u128_mul hhn hld,
    evalBinOp_u128_mul htn hld, evalBinOp_u128_mul hln htd,
    evalBinOp_u128_mul hhn htd, evalBinOp_u128_mul htn hhd,
    evalBinOp_u128_gt (u64_mul_lt_u128 hln hhd) (u64_mul_lt_u128 hhn hld),
    evalBinOp_u128_le (u64_mul_lt_u128 hhn htd) (u64_mul_lt_u128 htn hhd),
    evalBinOp_u128_lt (u64_mul_lt_u128 htn hld) (u64_mul_lt_u128 hln htd)]
  refine ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => ⟨fun h4 => ⟨fun h5 => ⟨fun h6 => ⟨fun h7 => ⟨fun h8 => ⟨rfl, ?_⟩, fun h8 => ⟨rfl, ?_⟩⟩, fun h7 => ⟨rfl, ?_⟩⟩, fun h6 => ⟨rfl, ?_⟩⟩, fun h5 => ⟨rfl, ?_⟩⟩, fun h4 => ⟨rfl, ?_⟩⟩, fun h3 => ⟨rfl, ?_⟩⟩, fun h2 => ⟨rfl, ?_⟩⟩, fun h1 => ⟨rfl, ?_⟩⟩
  · rw [ratLe_inc (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3)
      (Nat.le_of_not_lt (of_decide_eq_false h4)) (Nat.le_of_not_lt (of_decide_eq_false h5))
      (Nat.le_of_not_lt (of_decide_eq_false h6)) (of_decide_eq_false h7) (of_decide_eq_false h8)]
  · rw [ratLe_fail (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3)
      (Nat.le_of_not_lt (of_decide_eq_false h4)) (Nat.le_of_not_lt (of_decide_eq_false h5))
      (Nat.le_of_not_lt (of_decide_eq_false h6)) (of_decide_eq_false h7) (of_decide_eq_true h8)]
  · rw [ratLe_pass (of_decide_eq_false h1) (of_decide_eq_false h2) (of_decide_eq_false h3)
      (Nat.le_of_not_lt (of_decide_eq_false h4)) (Nat.le_of_not_lt (of_decide_eq_false h5))
      (Nat.le_of_not_lt (of_decide_eq_false h6)) (of_decide_eq_true h7)]
  · rw [ratLe_invalid_range (Or.inr (Or.inr (of_decide_eq_true h6)))]
  · rw [ratLe_invalid_range (Or.inr (Or.inl (of_decide_eq_true h5)))]
  · rw [ratLe_invalid_range (Or.inl (of_decide_eq_true h4))]
  · rw [ratLe_invalid_zero (Or.inr (Or.inr (of_decide_eq_true h3)))]
  · rw [ratLe_invalid_zero (Or.inr (Or.inl (of_decide_eq_true h2)))]
  · rw [ratLe_invalid_zero (Or.inl (of_decide_eq_true h1))]

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, verified_all_bodies, ?_⟩
  exact ⟨prove_retAddrValid, prove_encodeRetAddrRaw, prove_decodeRetAddrNode, prove_decodeRetAddrStmt,
         prove_retAddrMirRoundTrip, prove_checkedMulSafe, prove_checkedMulInBounds,
         prove_checkedAddInBounds, prove_checkedSubInBounds, prove_bitset256IsEmpty,
         prove_bitset256Contains, prove_bitset256Subset, prove_bitset256Intersects,
         prove_bitset256FramePreserved, prove_ratU64InUnit, prove_ratU64Le, prove_ratU64Lt,
         prove_ratU64Eq, prove_ratIntervalValidU64, prove_ratIntervalGeVerdictU64,
         prove_ratIntervalLeVerdictU64⟩

end Proof
