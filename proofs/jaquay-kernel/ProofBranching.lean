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

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-!
# Official Google Anneal Proof for `jaquay-kernel` (`v1.rs` — All 15 Branching Functions)

1. Discharges `BodyVerified` (universal MIR fault-freedom across ALL valid inputs)
   for all 15 branching functions in `crates/jaquay-kernel/src/v1.rs`.
2. Discharges universal (`∀`) functional correctness specs across ALL inputs for
   ALL 15 branching functions — including non-echo unbounded-`Int` arithmetic specs
   for `checked_add_safe`, `checked_sub_safe`, `sat_add_bounded`, `sat_sub_bounded`
   and direct MIR composition for `detour_push_packed`/`detour_top_packed`/`detour_pop_packed`.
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

private theorem bv128_toNat_ofNat (n : Nat) :
    (BitVec.ofNat 128 n).toNat = n % Nat.pow 2 128 := rfl

private theorem nat_mod_lt_eq {a b : Nat} (h : a < b) : Nat.mod a b = a :=
  Nat.mod_eq_of_lt h

private theorem mod128_mod64 (n : Nat) :
    Nat.mod (n % Nat.pow 2 128) (intWidthModulus .i64) = n % 2 ^ 64 := by
  change (n % (18446744073709551616 * 18446744073709551616)) % 18446744073709551616 =
    n % 18446744073709551616
  omega

private theorem mod128_mod128_mod64 (n : Nat) :
    Nat.mod ((Nat.mod n (Nat.pow 2 128)) % Nat.pow 2 128) (intWidthModulus .i64) = n % 2 ^ 64 := by
  change ((n % (18446744073709551616 * 18446744073709551616)) %
    (18446744073709551616 * 18446744073709551616)) % 18446744073709551616 =
    n % 18446744073709551616
  omega

private theorem bv128_eq_of_toNat {a b : BitVec 128} (h : a.toNat = b.toNat) : a = b :=
  bitVec_eq_of_toNat_eq h

private theorem retagDefId_zero_mkState (ls : List LocalSlot) :
    retagDefId 0 (mkState 0 0 ls) = mkState 0 0 ls := rfl

private theorem toNat_lt_u64 {x : BitVec 128} (hx : truncateBits .i64 x = x) :
    x.toNat < Nat.pow 2 64 := by
  rw [← hx, toNat_truncateBits]
  exact Nat.mod_lt _ (by decide)

private theorem toNat_lt_u32 {x : BitVec 128} (hx : truncateBits .i32 x = x) :
    x.toNat < Nat.pow 2 32 := by
  rw [← hx, toNat_truncateBits]
  exact Nat.mod_lt _ (by decide)

private theorem trunc64_0 : truncateBits .i64 (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_1 : truncateBits .i64 (BitVec.ofNat 128 1) = BitVec.ofNat 128 1 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_2 : truncateBits .i64 (BitVec.ofNat 128 2) = BitVec.ofNat 128 2 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_3 : truncateBits .i64 (BitVec.ofNat 128 3) = BitVec.ofNat 128 3 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_4 : truncateBits .i64 (BitVec.ofNat 128 4) = BitVec.ofNat 128 4 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_15 : truncateBits .i64 (BitVec.ofNat 128 15) = BitVec.ofNat 128 15 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc_depthMask : truncateBits .i64 Spec.depthMask = Spec.depthMask := trunc64_15
private theorem trunc64_32767 :
    truncateBits .i64 (BitVec.ofNat 128 32767) = BitVec.ofNat 128 32767 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_i64Max :
    truncateBits .i64 (BitVec.ofNat 128 9223372036854775807) =
      BitVec.ofNat 128 9223372036854775807 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_i64Min :
    truncateBits .i64 (BitVec.ofNat 128 9223372036854775808) =
      BitVec.ofNat 128 9223372036854775808 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc64_neg1 :
    truncateBits .i64 (BitVec.ofNat 128 18446744073709551615) =
      BitVec.ofNat 128 18446744073709551615 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_64 : truncateBits .i32 (BitVec.ofNat 128 64) = BitVec.ofNat 128 64 := by
  rw [← truncateBitsComp_eq]; rfl

private theorem i64MinInt_eq : Spec.i64MinInt = -9223372036854775808 := rfl
private theorem i64MaxInt_eq : Spec.i64MaxInt = 9223372036854775807 := rfl

private theorem decode_i64_0 : Spec.i64Dec (BitVec.ofNat 128 0) = 0 := rfl
private theorem decode_i64_max :
    Spec.i64Dec (BitVec.ofNat 128 9223372036854775807) = Spec.i64MaxInt := by
  unfold Spec.i64Dec Spec.i64MaxInt
  rw [decodeScalar_signed_of_lt_half (w := .i64) (by decide)]
  rfl
private theorem decode_i64_min :
    Spec.i64Dec (BitVec.ofNat 128 9223372036854775808) = Spec.i64MinInt := by
  unfold Spec.i64Dec Spec.i64MinInt
  rw [decodeScalar_signed_of_ge_half (w := .i64) (by decide) (by decide)]
  rfl
private theorem decode_i64_neg1 :
    Spec.i64Dec (BitVec.ofNat 128 18446744073709551615) = Int.negSucc 0 := by
  unfold Spec.i64Dec
  rw [decodeScalar_signed_of_ge_half (w := .i64) (by decide) (by decide)]
  rfl

/-! ## Entry Argument Validity & Environments -/

private theorem valid_u32_1 {body : Body} {a : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i32 false])
    (ha : Spec.isU32 a) :
    ValidEntryArgs body [Spec.u32Val a] := by
  unfold ValidEntryArgs; rw [hArgTys, checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, rfl⟩

private theorem valid_u64_1 {body : Body} {a : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false])
    (ha : Spec.isU64 a) :
    ValidEntryArgs body [Spec.u64Val a] := by
  unfold ValidEntryArgs; rw [hArgTys, checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, rfl⟩

private theorem valid_u64_2 {body : Body} {a b : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i64 false])
    (ha : Spec.isU64 a) (hb : Spec.isU64 b) :
    ValidEntryArgs body [Spec.u64Val a, Spec.u64Val b] := by
  unfold ValidEntryArgs; rw [hArgTys, checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b, rfl, hb⟩, rfl⟩

private theorem valid_u64_u32 {body : Body} {a b : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i32 false])
    (ha : Spec.isU64 a) (hb : Spec.isU32 b) :
    ValidEntryArgs body [Spec.u64Val a, Spec.u32Val b] := by
  unfold ValidEntryArgs; rw [hArgTys, checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b, rfl, hb⟩, rfl⟩

private theorem valid_nav {body : Body} {a b c : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount =
      [.int .i32 false, .int .i32 false, .int .i64 false])
    (ha : Spec.isU32 a) (hb : Spec.isU32 b) (hc : Spec.isU64 c) :
    ValidEntryArgs body [Spec.u32Val a, Spec.u32Val b, Spec.u64Val c] := by
  unfold ValidEntryArgs; rw [hArgTys, checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b, rfl, hb⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨c, rfl, hc⟩, rfl⟩

private theorem valid_i64_2 {body : Body} {a b : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 true, .int .i64 true])
    (ha : Spec.isI64 a) (hb : Spec.isI64 b) :
    ValidEntryArgs body [Spec.i64Val a, Spec.i64Val b] := by
  unfold ValidEntryArgs; rw [hArgTys, checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b, rfl, hb⟩, rfl⟩

private theorem valid_i64_3 {body : Body} {a b c : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount =
      [.int .i64 true, .int .i64 true, .int .i64 true])
    (ha : Spec.isI64 a) (hb : Spec.isI64 b) (hc : Spec.isI64 c) :
    ValidEntryArgs body [Spec.i64Val a, Spec.i64Val b, Spec.i64Val c] := by
  unfold ValidEntryArgs; rw [hArgTys, checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b, rfl, hb⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨c, rfl, hc⟩, rfl⟩

private theorem valid_i64_4 {body : Body} {a b c d : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount =
      [.int .i64 true, .int .i64 true, .int .i64 true, .int .i64 true])
    (ha : Spec.isI64 a) (hb : Spec.isI64 b) (hc : Spec.isI64 c) (hd : Spec.isI64 d) :
    ValidEntryArgs body [Spec.i64Val a, Spec.i64Val b, Spec.i64Val c, Spec.i64Val d] := by
  unfold ValidEntryArgs; rw [hArgTys, checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b, rfl, hb⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨c, rfl, hc⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨d, rfl, hd⟩, rfl⟩

private theorem valid_nav_inv {args : List Val}
    (hValid : ValidEntryArgs Captured.body_14 args) :
    ∃ a b c : BitVec 128,
      truncateBits .i32 a = a ∧ truncateBits .i32 b = b ∧ truncateBits .i64 c = c ∧
      args = [Spec.u32Val a, Spec.u32Val b, Spec.u64Val c] := by
  have hTys : (Captured.body_14.locals.drop 1).take Captured.body_14.argumentCount =
      [.int .i32 false, .int .i32 false, .int .i64 false] := rfl
  unfold ValidEntryArgs at hValid
  rw [hTys, checkArgsMatch_cons_iff] at hValid
  let ⟨v0, r0, h0, hv0, hValid1⟩ := hValid
  rw [checkArgsMatch_cons_iff] at hValid1
  let ⟨v1, r1, h1, hv1, hValid2⟩ := hValid1
  rw [checkArgsMatch_cons_iff] at hValid2
  let ⟨v2, r2, h2, hv2, hNil⟩ := hValid2
  have hr2 : r2 = [] := checkArgsMatch_nil_iff.mp hNil
  let ⟨a, haEq, haTr⟩ := checkVal_int_iff.mp hv0
  let ⟨b, hbEq, hbTr⟩ := checkVal_int_iff.mp hv1
  let ⟨c, hcEq, hcTr⟩ := checkVal_int_iff.mp hv2
  subst h0; subst h1; subst h2; subst hr2; subst haEq; subst hbEq; subst hcEq
  exact ⟨a, b, c, haTr, hbTr, hcTr, rfl⟩

private theorem valid_i64_4_inv {body : Body}
    (hTys : (body.locals.drop 1).take body.argumentCount =
      [.int .i64 true, .int .i64 true, .int .i64 true, .int .i64 true])
    {args : List Val} (hValid : ValidEntryArgs body args) :
    ∃ a b c d : BitVec 128,
      truncateBits .i64 a = a ∧ truncateBits .i64 b = b ∧
      truncateBits .i64 c = c ∧ truncateBits .i64 d = d ∧
      args = [Spec.i64Val a, Spec.i64Val b, Spec.i64Val c, Spec.i64Val d] := by
  unfold ValidEntryArgs at hValid
  rw [hTys, checkArgsMatch_cons_iff] at hValid
  let ⟨v0, r0, h0, hv0, hValid1⟩ := hValid
  rw [checkArgsMatch_cons_iff] at hValid1
  let ⟨v1, r1, h1, hv1, hValid2⟩ := hValid1
  rw [checkArgsMatch_cons_iff] at hValid2
  let ⟨v2, r2, h2, hv2, hValid3⟩ := hValid2
  rw [checkArgsMatch_cons_iff] at hValid3
  let ⟨v3, r3, h3, hv3, hNil⟩ := hValid3
  have hr3 : r3 = [] := checkArgsMatch_nil_iff.mp hNil
  let ⟨a, haEq, haTr⟩ := checkVal_int_iff.mp hv0
  let ⟨b, hbEq, hbTr⟩ := checkVal_int_iff.mp hv1
  let ⟨c, hcEq, hcTr⟩ := checkVal_int_iff.mp hv2
  let ⟨d, hdEq, hdTr⟩ := checkVal_int_iff.mp hv3
  subst h0; subst h1; subst h2; subst h3; subst hr3
  subst haEq; subst hbEq; subst hcEq; subst hdEq
  exact ⟨a, b, c, d, haTr, hbTr, hcTr, hdTr, rfl⟩

private def envU32_1 (a : BitVec 128) : SymEnv := fun _ => Spec.u32Val a
private def envU64_1 (a : BitVec 128) : SymEnv := fun _ => Spec.u64Val a
private def envU64_2 (a b : BitVec 128) : SymEnv | 0 => Spec.u64Val a | _ => Spec.u64Val b
private def envU64U32 (a b : BitVec 128) : SymEnv | 0 => Spec.u64Val a | _ => Spec.u32Val b
private def envNav (a b c : BitVec 128) : SymEnv
  | 0 => Spec.u32Val a | 1 => Spec.u32Val b | _ => Spec.u64Val c
private def env2 (a b : BitVec 128) : SymEnv | 0 => Spec.i64Val a | _ => Spec.i64Val b
private def env3 (a b c : BitVec 128) : SymEnv
  | 0 => Spec.i64Val a | 1 => Spec.i64Val b | _ => Spec.i64Val c
private def env4 (a b c d : BitVec 128) : SymEnv
  | 0 => Spec.i64Val a | 1 => Spec.i64Val b | 2 => Spec.i64Val c | _ => Spec.i64Val d

private def symArgsU32_1 : List SymVal := [.scalar (.var 0 .i32 false)]
private def symArgsU64_1 : List SymVal := [.scalar (.var 0 .i64 false)]
private def symArgsU64_2 : List SymVal := [.scalar (.var 0 .i64 false), .scalar (.var 1 .i64 false)]
private def symArgsU64U32 : List SymVal := [.scalar (.var 0 .i64 false), .scalar (.var 1 .i32 false)]
private def symArgsNav : List SymVal :=
  [.scalar (.var 0 .i32 false), .scalar (.var 1 .i32 false), .scalar (.var 2 .i64 false)]
private def symArgs2 : List SymVal := [.scalar (.var 0 .i64 true), .scalar (.var 1 .i64 true)]
private def symArgs3 : List SymVal :=
  [.scalar (.var 0 .i64 true), .scalar (.var 1 .i64 true), .scalar (.var 2 .i64 true)]
private def symArgs4 : List SymVal :=
  [.scalar (.var 0 .i64 true), .scalar (.var 1 .i64 true),
   .scalar (.var 2 .i64 true), .scalar (.var 3 .i64 true)]

private theorem eval_symArgsU32_1 {a : BitVec 128} (ha : Spec.isU32 a) :
    symArgsU32_1.map (SymVal.eval (envU32_1 a)) = [Spec.u32Val a] := by
  simp [symArgsU32_1, SymVal.eval, SymScalar.eval, envU32_1, Spec.u32Val, truncateBitsComp_eq]
  exact ha

private theorem eval_symArgsU64_1 {a : BitVec 128} (ha : Spec.isU64 a) :
    symArgsU64_1.map (SymVal.eval (envU64_1 a)) = [Spec.u64Val a] := by
  simp [symArgsU64_1, SymVal.eval, SymScalar.eval, envU64_1, Spec.u64Val, truncateBitsComp_eq]
  exact ha

private theorem eval_symArgsU64_2 {a b : BitVec 128} (ha : Spec.isU64 a) (hb : Spec.isU64 b) :
    symArgsU64_2.map (SymVal.eval (envU64_2 a b)) = [Spec.u64Val a, Spec.u64Val b] := by
  simp [symArgsU64_2, SymVal.eval, SymScalar.eval, envU64_2, Spec.u64Val, truncateBitsComp_eq]
  exact ⟨ha, hb⟩

private theorem eval_symArgsU64U32 {a b : BitVec 128} (ha : Spec.isU64 a) (hb : Spec.isU32 b) :
    symArgsU64U32.map (SymVal.eval (envU64U32 a b)) = [Spec.u64Val a, Spec.u32Val b] := by
  simp [symArgsU64U32, SymVal.eval, SymScalar.eval, envU64U32, Spec.u64Val, Spec.u32Val,
        truncateBitsComp_eq]
  exact ⟨ha, hb⟩

private theorem eval_symArgsNav {a b c : BitVec 128}
    (ha : Spec.isU32 a) (hb : Spec.isU32 b) (hc : Spec.isU64 c) :
    symArgsNav.map (SymVal.eval (envNav a b c)) =
      [Spec.u32Val a, Spec.u32Val b, Spec.u64Val c] := by
  simp [symArgsNav, SymVal.eval, SymScalar.eval, envNav, Spec.u32Val, Spec.u64Val,
        truncateBitsComp_eq]
  exact ⟨ha, hb, hc⟩

private theorem eval_symArgs2 {a b : BitVec 128} (ha : Spec.isI64 a) (hb : Spec.isI64 b) :
    symArgs2.map (SymVal.eval (env2 a b)) = [Spec.i64Val a, Spec.i64Val b] := by
  simp [symArgs2, SymVal.eval, SymScalar.eval, env2, Spec.i64Val, truncateBitsComp_eq]
  exact ⟨ha, hb⟩

private theorem eval_symArgs3 {a b c : BitVec 128}
    (ha : Spec.isI64 a) (hb : Spec.isI64 b) (hc : Spec.isI64 c) :
    symArgs3.map (SymVal.eval (env3 a b c)) = [Spec.i64Val a, Spec.i64Val b, Spec.i64Val c] := by
  simp [symArgs3, SymVal.eval, SymScalar.eval, env3, Spec.i64Val, truncateBitsComp_eq]
  exact ⟨ha, hb, hc⟩

private theorem eval_symArgs4 {a b c d : BitVec 128}
    (ha : Spec.isI64 a) (hb : Spec.isI64 b) (hc : Spec.isI64 c) (hd : Spec.isI64 d) :
    symArgs4.map (SymVal.eval (env4 a b c d)) =
      [Spec.i64Val a, Spec.i64Val b, Spec.i64Val c, Spec.i64Val d] := by
  simp [symArgs4, SymVal.eval, SymScalar.eval, env4, Spec.i64Val, truncateBitsComp_eq]
  exact ⟨ha, hb, hc, hd⟩

/-! ## Signed 64-Bit Unbounded-`Int` Bridge Lemmas -/

private theorem i64Dec_bounds (x : BitVec 128) :
    Spec.i64MinInt ≤ Spec.i64Dec x ∧ Spec.i64Dec x ≤ Spec.i64MaxInt := by
  have hDec : Spec.i64Dec x = decodeScalar ⟨.i64, true, truncateBits .i64 x⟩ := by
    unfold Spec.i64Dec decodeScalar; dsimp only; rw [truncateBits_idem]
  rw [hDec, i64MinInt_eq, i64MaxInt_eq]
  have hLtMod : (truncateBits .i64 x).toNat < intWidthModulus .i64 := by
    rw [toNat_truncateBits]; exact Nat.mod_lt _ (by decide)
  cases Nat.lt_or_ge (truncateBits .i64 x).toNat (intWidthHalfModulus .i64) with
  | inl hLt =>
    rw [decodeScalar_signed_of_lt_half hLt]
    have hLt' : (truncateBits .i64 x).toNat < 9223372036854775808 := hLt
    rw [Int.ofNat_eq_natCast]; omega
  | inr hGe =>
    rw [decodeScalar_signed_of_ge_half hGe hLtMod]
    have hGe' : 9223372036854775808 ≤ (truncateBits .i64 x).toNat := hGe
    have hLt' : (truncateBits .i64 x).toNat < 18446744073709551616 := hLtMod
    change -9223372036854775808 ≤ Int.negSucc (18446744073709551616 - (truncateBits .i64 x).toNat - 1) ∧
           Int.negSucc (18446744073709551616 - (truncateBits .i64 x).toNat - 1) ≤ 9223372036854775807
    rw [Int.negSucc_eq]; omega

private theorem i64OfInt_i64Dec {x : BitVec 128} (hx : truncateBits .i64 x = x) :
    Spec.i64OfInt (Spec.i64Dec x) = x := by
  have hLtMod : x.toNat < intWidthModulus .i64 := toNat_lt_u64 hx
  apply bv128_eq_of_toNat
  unfold Spec.i64OfInt Spec.i64Dec
  rw [toNat_truncateBits]
  cases Nat.lt_or_ge x.toNat (intWidthHalfModulus .i64) with
  | inl hLt =>
    rw [decodeScalar_signed_of_lt_half hLt]
    unfold bvOfInt intEmod
    rw [bv128_toNat_ofNat]
    have hLt64 : x.toNat < 18446744073709551616 := hLtMod
    have hLt128 : x.toNat < Nat.pow 2 128 := Nat.lt_trans hLt64 (by decide)
    change Nat.mod (Nat.mod (Nat.mod x.toNat (Nat.pow 2 128)) (Nat.pow 2 128)) 18446744073709551616 = x.toNat
    rw [nat_mod_lt_eq hLt128, nat_mod_lt_eq hLt128, nat_mod_lt_eq hLt64]
  | inr hGe =>
    rw [decodeScalar_signed_of_ge_half hGe hLtMod]
    unfold bvOfInt intEmod
    rw [bv128_toNat_ofNat]
    have hGe' : 9223372036854775808 ≤ x.toNat := hGe
    have hLt' : x.toNat < 18446744073709551616 := hLtMod
    let m : Nat := 18446744073709551616 - x.toNat - 1
    have hmLt : m < 9223372036854775808 := by omega
    have hm128 : m < Nat.pow 2 128 := Nat.lt_trans hmLt (by decide)
    have hSub : (Int.subNatNat (Nat.pow 2 128) (Nat.succ (Nat.mod m (Nat.pow 2 128)))).toNat =
        Nat.pow 2 128 - (m + 1) := by
      rw [nat_mod_lt_eq hm128, Int.subNatNat_eq_coe]
      have : m + 1 ≤ Nat.pow 2 128 := Nat.succ_le_of_lt hm128
      omega
    change Nat.mod (Nat.mod (Int.subNatNat (Nat.pow 2 128) (Nat.succ (Nat.mod m (Nat.pow 2 128)))).toNat (Nat.pow 2 128)) 18446744073709551616 = x.toNat
    rw [hSub]
    have hSubLt : Nat.pow 2 128 - (m + 1) < Nat.pow 2 128 := by
      have : 0 < m + 1 := Nat.succ_pos m
      have : m + 1 ≤ Nat.pow 2 128 := Nat.succ_le_of_lt hm128
      omega
    rw [nat_mod_lt_eq hSubLt]
    have hPow128 : Nat.pow 2 128 = 18446744073709551616 * 18446744073709551616 := by decide
    rw [hPow128]
    change (18446744073709551616 * 18446744073709551616 - (m + 1)) % 18446744073709551616 = x.toNat
    omega

private theorem i64Dec_i64OfInt_of_bounds {v : Int}
    (hLo : Spec.i64MinInt ≤ v) (hHi : v ≤ Spec.i64MaxInt) :
    Spec.i64Dec (Spec.i64OfInt v) = v := by
  rw [i64MinInt_eq] at hLo
  rw [i64MaxInt_eq] at hHi
  unfold Spec.i64Dec Spec.i64OfInt
  cases v with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at hHi
    have hn : n < 9223372036854775808 := by omega
    have hToNat : (truncateBits .i64 (bvOfInt 128 (Int.ofNat n))).toNat = n := by
      rw [toNat_truncateBits]; unfold bvOfInt intEmod; rw [bv128_toNat_ofNat]
      have hn128 : n < Nat.pow 2 128 := Nat.lt_trans hn (by decide)
      change Nat.mod (Nat.mod (Nat.mod n (Nat.pow 2 128)) (Nat.pow 2 128)) 18446744073709551616 = n
      rw [nat_mod_lt_eq hn128, nat_mod_lt_eq hn128, nat_mod_lt_eq (Nat.lt_trans hn (by decide))]
    rw [decodeScalar_signed_of_lt_half (w := .i64) (by rw [hToNat]; exact hn), hToNat]
  | negSucc m =>
    rw [Int.negSucc_eq] at hLo
    have hm : m < 9223372036854775808 := by omega
    have hToNat : (truncateBits .i64 (bvOfInt 128 (Int.negSucc m))).toNat =
        18446744073709551616 - (m + 1) := by
      rw [toNat_truncateBits]; unfold bvOfInt intEmod; rw [bv128_toNat_ofNat]
      have hm128 : m < Nat.pow 2 128 := Nat.lt_trans hm (by decide)
      have hSub : (Int.subNatNat (Nat.pow 2 128) (Nat.succ (Nat.mod m (Nat.pow 2 128)))).toNat =
          Nat.pow 2 128 - (m + 1) := by
        rw [nat_mod_lt_eq hm128, Int.subNatNat_eq_coe]
        have : m + 1 ≤ Nat.pow 2 128 := Nat.succ_le_of_lt hm128
        omega
      change Nat.mod (Nat.mod (Int.subNatNat (Nat.pow 2 128) (Nat.succ (Nat.mod m (Nat.pow 2 128)))).toNat (Nat.pow 2 128)) 18446744073709551616 = _
      rw [hSub]
      have hSubLt : Nat.pow 2 128 - (m + 1) < Nat.pow 2 128 := by
        have : 0 < m + 1 := Nat.succ_pos m
        have : m + 1 ≤ Nat.pow 2 128 := Nat.succ_le_of_lt hm128
        omega
      rw [nat_mod_lt_eq hSubLt]
      have hPow128 : Nat.pow 2 128 = 18446744073709551616 * 18446744073709551616 := by decide
      rw [hPow128]
      change (18446744073709551616 * 18446744073709551616 - (m + 1)) % 18446744073709551616 = 18446744073709551616 - (m + 1)
      omega
    have hGe : intWidthHalfModulus .i64 ≤ (truncateBits .i64 (bvOfInt 128 (Int.negSucc m))).toNat := by
      rw [hToNat]; change 9223372036854775808 ≤ 18446744073709551616 - (m + 1); omega
    have hLt : (truncateBits .i64 (bvOfInt 128 (Int.negSucc m))).toNat < intWidthModulus .i64 := by
      rw [hToNat]; change 18446744073709551616 - (m + 1) < 18446744073709551616; omega
    rw [decodeScalar_signed_of_ge_half hGe hLt, hToNat]
    change Int.negSucc (18446744073709551616 - (18446744073709551616 - (m + 1)) - 1) = Int.negSucc m
    omega

/-! ## Operator Reduction Lemmas -/

private theorem trunc_u64Or (x y : BitVec 128) :
    truncateBits .i64 (Spec.u64Or x y) = Spec.u64Or x y := truncateBits_idem .i64 _
private theorem trunc_u64And (x y : BitVec 128) :
    truncateBits .i64 (Spec.u64And x y) = Spec.u64And x y := truncateBits_idem .i64 _
private theorem trunc_u64Not (x : BitVec 128) :
    truncateBits .i64 (Spec.u64Not x) = Spec.u64Not x := truncateBits_idem .i64 _
private theorem trunc_u64ShlNat (x : BitVec 128) (n : Nat) :
    truncateBits .i64 (Spec.u64ShlNat x n) = Spec.u64ShlNat x n := truncateBits_idem .i64 _
private theorem trunc_u64ShrNat (x : BitVec 128) (n : Nat) :
    truncateBits .i64 (Spec.u64ShrNat x n) = Spec.u64ShrNat x n := truncateBits_idem .i64 _

private theorem evalBinOp_u64_bitOr (x y : BitVec 128) :
    evalBinOp .bitOr (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64Or (truncateBits .i64 x) (truncateBits .i64 y)⟩) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.u64Or]

private theorem evalBinOp_u64_bitAnd (x y : BitVec 128) :
    evalBinOp .bitAnd (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64And (truncateBits .i64 x) (truncateBits .i64 y)⟩) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.u64And]

private theorem evalUnOp_u64_not (x : BitVec 128) :
    evalUnOp .not (.scalar ⟨.i64, false, x⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64Not x⟩) := by
  simp [evalUnOp, truncateScalar, Spec.u64Not]

private theorem evalBinOp_u64_ne (x y : BitVec 128) :
    evalBinOp .ne (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.bool (decodeScalar ⟨.i64, false, x⟩ != decodeScalar ⟨.i64, false, y⟩)) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq]

private theorem evalBinOp_u64_eq_nat {x : BitVec 128} {n : Nat}
    (hx : truncateBits .i64 x = x) (hn : n < Nat.pow 2 64) :
    evalBinOp .eq (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, BitVec.ofNat 128 n⟩) =
      .ok (.bool (x.toNat == n)) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  have h1 : decodeScalar ⟨.i64, false, x⟩ = Int.ofNat x.toNat :=
    decodeScalar_unsigned_of_lt (toNat_lt_u64 hx)
  have h2 : decodeScalar ⟨.i64, false, BitVec.ofNat 128 n⟩ = Int.ofNat n := by
    rw [decodeScalar_unsigned_of_lt (w := .i64)]
    · rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]
    · rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide))]; exact hn
  rw [h1, h2]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u32_lt_64 {idx : BitVec 128} (hIdx : truncateBits .i32 idx = idx) :
    evalBinOp .lt (.scalar ⟨.i32, false, idx⟩) (.scalar ⟨.i32, false, BitVec.ofNat 128 64⟩) =
      .ok (.bool (decide (idx.toNat < 64))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq]
  have h1 : decodeScalar ⟨.i32, false, idx⟩ = Int.ofNat idx.toNat :=
    decodeScalar_unsigned_of_lt (toNat_lt_u32 hIdx)
  have h2 : decodeScalar ⟨.i32, false, BitVec.ofNat 128 64⟩ = Int.ofNat 64 := by
    rw [decodeScalar_unsigned_of_lt (w := .i32) (by decide)]; rfl
  rw [h1, h2]
  apply congrArg (Except.ok ∘ Val.bool)
  exact decide_eq_of_iff (by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; omega)

private theorem evalBinOp_u64_shl_nat {x r : BitVec 128} {w : IntWidth} {s : Bool} {n : Nat}
    (hx : truncateBits .i64 x = x)
    (hr : decodeScalar ⟨w, s, r⟩ = Int.ofNat n) (hn : n < 64) :
    evalBinOp .shl (.scalar ⟨.i64, false, x⟩) (.scalar ⟨w, s, r⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64ShlNat x n⟩) := by
  dsimp only [evalBinOp]
  rw [ite_bool_true (b := BinOp.shl.isShift) rfl]
  dsimp only [evalShiftOp]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u64 hx), hr]
  have hMod : intEmod (Int.ofNat n) (Int.ofNat (IntWidth.bitWidth .i64)) = Int.ofNat n := by
    change Int.ofNat (n % 64) = Int.ofNat n
    rw [Nat.mod_eq_of_lt hn]
  rw [hMod]
  dsimp only [Int.toNat]
  rw [truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.shl.isUnchecked)) (Bool.and_false _)]
  rfl

private theorem evalBinOp_u64_shr_nat {x r : BitVec 128} {w : IntWidth} {s : Bool} {n : Nat}
    (hx : truncateBits .i64 x = x)
    (hr : decodeScalar ⟨w, s, r⟩ = Int.ofNat n) (hn : n < 64) :
    evalBinOp .shr (.scalar ⟨.i64, false, x⟩) (.scalar ⟨w, s, r⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64ShrNat x n⟩) := by
  dsimp only [evalBinOp]
  rw [ite_bool_true (b := BinOp.shr.isShift) rfl]
  dsimp only [evalShiftOp]
  rw [decodeScalar_unsigned_of_lt (toNat_lt_u64 hx), hr]
  have hMod : intEmod (Int.ofNat n) (Int.ofNat (IntWidth.bitWidth .i64)) = Int.ofNat n := by
    change Int.ofNat (n % 64) = Int.ofNat n
    rw [Nat.mod_eq_of_lt hn]
  rw [hMod]
  dsimp only [Int.toNat]
  rw [truncateScalar_unsigned_eq]
  dsimp only
  rw [ite_bool_false (b := (_ && BinOp.shr.isUnchecked)) (Bool.and_false _)]
  rfl

private theorem evalBinOp_i64_lt (x y : BitVec 128) :
    evalBinOp .lt (.scalar ⟨.i64, true, x⟩) (.scalar ⟨.i64, true, y⟩) =
      .ok (.bool (decide (Spec.i64Dec x < Spec.i64Dec y))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.i64Dec]
  exact congrArg (Except.ok ∘ Val.bool) (decide_eq_of_iff Iff.rfl)

private theorem evalBinOp_i64_le (x y : BitVec 128) :
    evalBinOp .le (.scalar ⟨.i64, true, x⟩) (.scalar ⟨.i64, true, y⟩) =
      .ok (.bool (decide (Spec.i64Dec x ≤ Spec.i64Dec y))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.i64Dec]
  exact congrArg (Except.ok ∘ Val.bool) (decide_eq_of_iff Iff.rfl)

private theorem evalBinOp_i64_gt (x y : BitVec 128) :
    evalBinOp .gt (.scalar ⟨.i64, true, x⟩) (.scalar ⟨.i64, true, y⟩) =
      .ok (.bool (decide (Spec.i64Dec y < Spec.i64Dec x))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.i64Dec]
  exact congrArg (Except.ok ∘ Val.bool) (decide_eq_of_iff Iff.rfl)

private theorem evalBinOp_i64_ge (x y : BitVec 128) :
    evalBinOp .ge (.scalar ⟨.i64, true, x⟩) (.scalar ⟨.i64, true, y⟩) =
      .ok (.bool (decide (Spec.i64Dec y ≤ Spec.i64Dec x))) := by
  simp only [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.i64Dec]
  exact congrArg (Except.ok ∘ Val.bool) (decide_eq_of_iff Iff.rfl)

private theorem evalBinOp_i64_eq (x y : BitVec 128) :
    evalBinOp .eq (.scalar ⟨.i64, true, x⟩) (.scalar ⟨.i64, true, y⟩) =
      .ok (.bool (Spec.i64Dec x == Spec.i64Dec y)) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.i64Dec]

private theorem evalBinOp_i64_ne (x y : BitVec 128) :
    evalBinOp .ne (.scalar ⟨.i64, true, x⟩) (.scalar ⟨.i64, true, y⟩) =
      .ok (.bool (Spec.i64Dec x != Spec.i64Dec y)) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.i64Dec]

private theorem evalBinOp_i64_add (x y : BitVec 128) :
    evalBinOp .add (.scalar ⟨.i64, true, x⟩) (.scalar ⟨.i64, true, y⟩) =
      .ok (.scalar ⟨.i64, true, Spec.i64OfInt (Spec.i64Dec x + Spec.i64Dec y)⟩) :=
  evalBinOp_add_eq .i64 true x y

private theorem evalBinOp_i64_sub (x y : BitVec 128) :
    evalBinOp .sub (.scalar ⟨.i64, true, x⟩) (.scalar ⟨.i64, true, y⟩) =
      .ok (.scalar ⟨.i64, true, Spec.i64OfInt (Spec.i64Dec x - Spec.i64Dec y)⟩) :=
  evalBinOp_sub_eq .i64 true x y

/-! ## Single-Body `symExecTree` Lifting -/

private theorem bodyVerified_of_symExecTree {defId : DefId} {body : Body}
    {fuel : Nat} {symArgs : List SymVal} {t : SymPathTree}
    (hBody : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmitted Captured.program body = true)
    (hNoCall : bodyHasAnyCall body = false)
    (hTree : symExecTree body fuel (symEntry body symArgs) = some t)
    (hCover : ∀ args : List Val, ValidEntryArgs body args →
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

/-! ## Universal `BodyVerified` Across All 15 Branching Bodies -/

private theorem verified_body_9 :
    BodyVerified Captured.program 9 Captured.body_9 (fun _ => True) := by
  refine bodyVerified_of_symExecTree (fuel := 128) (symArgs := symArgs4)
    rfl rfl rfl (rfl : symExecTree Captured.body_9 128 (symEntry Captured.body_9 symArgs4) = some _)
    (fun args hValid => ?_)
  let ⟨a, b, lo, hi, ha, hb, hLo, hHi, hEq⟩ := valid_i64_4_inv rfl hValid
  refine ⟨env4 a b lo hi, ?_, ?_⟩
  · rw [hEq]; exact eval_symArgs4 ha hb hLo hHi
  · dsimp only [SymTreeHolds]
    repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _)

private theorem verified_body_10 :
    BodyVerified Captured.program 10 Captured.body_10 (fun _ => True) := by
  refine bodyVerified_of_symExecTree (fuel := 128) (symArgs := symArgs4)
    rfl rfl rfl (rfl : symExecTree Captured.body_10 128 (symEntry Captured.body_10 symArgs4) = some _)
    (fun args hValid => ?_)
  let ⟨a, b, lo, hi, ha, hb, hLo, hHi, hEq⟩ := valid_i64_4_inv rfl hValid
  refine ⟨env4 a b lo hi, ?_, ?_⟩
  · rw [hEq]; exact eval_symArgs4 ha hb hLo hHi
  · dsimp only [SymTreeHolds]
    repeat (first | exact ⟨rfl, trivial⟩ | constructor | intro _)

private theorem verified_body_14 :
    BodyVerified Captured.program 14 Captured.body_14 (fun _ => True) := by
  refine bodyVerified_of_symExecTree (fuel := 32) (symArgs := symArgsNav)
    rfl rfl rfl (rfl : symExecTree Captured.body_14 32 (symEntry Captured.body_14 symArgsNav) = some _)
    (fun args hValid => ?_)
  let ⟨a, b, c, ha, hb, hc, hEq⟩ := valid_nav_inv hValid
  refine ⟨envNav a b c, ?_, ?_⟩
  · rw [hEq]; exact eval_symArgsNav ha hb hc
  · dsimp only [SymTreeHolds]
    exact ⟨fun _ => ⟨rfl, trivial⟩, fun _ => ⟨fun _ => ⟨rfl, trivial⟩, fun _ => ⟨rfl, trivial⟩⟩⟩

private theorem verified_all_bodies :
    ∀ id body,
      Trusted.MirSemantics.getElem? Captured.program.bodies id = some body →
      BodyVerified Captured.program id body (fun _ => True) := by
  intro id body found
  match id with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 11 | 12 | 13 =>
      have same : _ = body := Option.some.inj found
      subst body
      exact bodyVerified_of_autoVerifyAcyclic found rfl rfl
  | 9 =>
      have same : _ = body := Option.some.inj found
      subst body
      exact verified_body_9
  | 10 =>
      have same : _ = body := Option.some.inj found
      subst body
      exact verified_body_10
  | 14 =>
      have same : _ = body := Option.some.inj found
      subst body
      exact verified_body_14
  | _ + 15 => cases found

/-! ## Group 1: Total 64-Bit BitSet & NavMap Shift Guards -/

private theorem prove_bitsetBit : Spec.bitsetBitSpec Captured.program := by
  intro idx hIdx
  refine bodyReturns_of_symExecTree
    (name := "bitset_bit") (defId := 0) (body := Captured.body_0) (fuel := 32)
    rfl rfl rfl rfl (eval_symArgsU32_1 hIdx) (valid_u32_1 rfl hIdx)
    (rfl : symExecTree Captured.body_0 32 (symEntry Captured.body_0 symArgsU32_1) = some _)
    ?_
  unfold Spec.isU32 at hIdx
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             truncateBitsComp_eq, envU32_1, Spec.u32Val, Spec.u64Val,
             hIdx, trunc32_64, trunc64_0, trunc64_1, evalBinOp_u32_lt_64 hIdx]
  refine ⟨fun hF => ⟨rfl, ?_⟩, fun hT => ⟨rfl, ?_⟩⟩
  · simp [hF]
  · have hLt : idx.toNat < 64 := of_decide_eq_true hT
    rw [evalBinOp_u64_shl_nat trunc64_1 (decodeScalar_unsigned_of_lt (toNat_lt_u32 hIdx)) hLt]
    simp [hT]

private theorem prove_bitsetContains : Spec.bitsetContainsSpec Captured.program := by
  intro set idx hSet hIdx
  refine bodyReturns_of_symExecTree
    (name := "bitset_contains") (defId := 1) (body := Captured.body_1) (fuel := 32)
    rfl rfl rfl rfl (eval_symArgsU64U32 hSet hIdx) (valid_u64_u32 rfl hSet hIdx)
    (rfl : symExecTree Captured.body_1 32 (symEntry Captured.body_1 symArgsU64U32) = some _)
    ?_
  unfold Spec.isU64 at hSet; unfold Spec.isU32 at hIdx
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             truncateBitsComp_eq, envU64U32, Spec.u32Val, Spec.u64Val,
             hSet, hIdx, trunc32_64, trunc64_0, trunc64_1, evalBinOp_u32_lt_64 hIdx]
  refine ⟨fun hF => ⟨rfl, ?_⟩, fun hT => ⟨rfl, ?_⟩⟩
  · simp [hF]
  · have hLt : idx.toNat < 64 := of_decide_eq_true hT
    rw [evalBinOp_u64_shr_nat hSet (decodeScalar_unsigned_of_lt (toNat_lt_u32 hIdx)) hLt]
    simp [evalBinOp_u64_bitAnd, evalBinOp_u64_ne, trunc_u64ShrNat, trunc64_1, hT]

private theorem prove_bitsetInsert : Spec.bitsetInsertSpec Captured.program := by
  intro set idx hSet hIdx
  refine bodyReturns_of_symExecTree
    (name := "bitset_insert") (defId := 2) (body := Captured.body_2) (fuel := 32)
    rfl rfl rfl rfl (eval_symArgsU64U32 hSet hIdx) (valid_u64_u32 rfl hSet hIdx)
    (rfl : symExecTree Captured.body_2 32 (symEntry Captured.body_2 symArgsU64U32) = some _)
    ?_
  unfold Spec.isU64 at hSet; unfold Spec.isU32 at hIdx
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             truncateBitsComp_eq, envU64U32, Spec.u32Val, Spec.u64Val,
             hSet, hIdx, trunc32_64, trunc64_1, evalBinOp_u32_lt_64 hIdx]
  refine ⟨fun hF => ⟨rfl, ?_⟩, fun hT => ⟨rfl, ?_⟩⟩
  · simp [hF]
  · have hLt : idx.toNat < 64 := of_decide_eq_true hT
    rw [evalBinOp_u64_shl_nat trunc64_1 (decodeScalar_unsigned_of_lt (toNat_lt_u32 hIdx)) hLt]
    simp [evalBinOp_u64_bitOr, trunc_u64ShlNat, hSet, hT]

private theorem prove_bitsetRemove : Spec.bitsetRemoveSpec Captured.program := by
  intro set idx hSet hIdx
  refine bodyReturns_of_symExecTree
    (name := "bitset_remove") (defId := 3) (body := Captured.body_3) (fuel := 32)
    rfl rfl rfl rfl (eval_symArgsU64U32 hSet hIdx) (valid_u64_u32 rfl hSet hIdx)
    (rfl : symExecTree Captured.body_3 32 (symEntry Captured.body_3 symArgsU64U32) = some _)
    ?_
  unfold Spec.isU64 at hSet; unfold Spec.isU32 at hIdx
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalUnOpComp_eq,
             evalBinOpComp_eq, truncateBitsComp_eq, envU64U32, Spec.u32Val, Spec.u64Val,
             hSet, hIdx, trunc32_64, trunc64_1, evalBinOp_u32_lt_64 hIdx]
  refine ⟨fun hF => ⟨rfl, ?_⟩, fun hT => ⟨rfl, ?_⟩⟩
  · simp [hF]
  · have hLt : idx.toNat < 64 := of_decide_eq_true hT
    rw [evalBinOp_u64_shl_nat trunc64_1 (decodeScalar_unsigned_of_lt (toNat_lt_u32 hIdx)) hLt]
    simp [evalUnOp_u64_not, evalBinOp_u64_bitAnd, trunc_u64Not, hSet, hT]

private theorem prove_navCanStep : Spec.navCanStepSpec Captured.program := by
  intro fromR toR mask hFrom hTo hMask
  refine bodyReturns_of_symExecTree
    (name := "nav_can_step") (defId := 14) (body := Captured.body_14) (fuel := 32)
    rfl rfl rfl rfl (eval_symArgsNav hFrom hTo hMask) (valid_nav rfl hFrom hTo hMask)
    (rfl : symExecTree Captured.body_14 32 (symEntry Captured.body_14 symArgsNav) = some _)
    ?_
  unfold Spec.isU32 at hFrom hTo; unfold Spec.isU64 at hMask
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             truncateBitsComp_eq, envNav, Spec.u32Val, Spec.u64Val,
             hFrom, hTo, hMask, trunc32_64, trunc64_0, trunc64_1,
             evalBinOp_u32_lt_64 hFrom, evalBinOp_u32_lt_64 hTo]
  refine ⟨fun hF1 => ⟨rfl, ?_⟩, fun hT1 => ⟨fun hF2 => ⟨rfl, ?_⟩, fun hT2 => ⟨rfl, ?_⟩⟩⟩
  · simp [hF1]
  · simp [hT1, hF2]
  · have hLt : toR.toNat < 64 := of_decide_eq_true hT2
    rw [evalBinOp_u64_shr_nat hMask (decodeScalar_unsigned_of_lt (toNat_lt_u32 hTo)) hLt]
    simp [evalBinOp_u64_bitAnd, evalBinOp_u64_ne, trunc_u64ShrNat, trunc64_1, hT1, hT2]

/-! ## Group 2: Signed 64-Bit Bounds & Non-Echo Unbounded-`Int` Arithmetic -/

private theorem prove_inBounds : Spec.inBoundsSpec Captured.program := by
  intro val lo hi hVal hLo hHi
  refine bodyReturns_of_symExecTree
    (name := "in_bounds") (defId := 4) (body := Captured.body_4) (fuel := 24)
    rfl rfl rfl rfl (eval_symArgs3 hVal hLo hHi) (valid_i64_3 rfl hVal hLo hHi)
    (rfl : symExecTree Captured.body_4 24 (symEntry Captured.body_4 symArgs3) = some _)
    ?_
  unfold Spec.isI64 at hVal hLo hHi
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             evalBinOp_i64_ge, evalBinOp_i64_le, truncateBitsComp_eq,
             env3, Spec.i64Val, hVal, hLo, hHi]
  refine ⟨fun h => ⟨rfl, ?_⟩, fun h => ⟨rfl, ?_⟩⟩ <;> simp [h]

private theorem prove_clampI64 : Spec.clampI64Spec Captured.program := by
  intro val lo hi hVal hLo hHi
  refine bodyReturns_of_symExecTree
    (name := "clamp_i64") (defId := 5) (body := Captured.body_5) (fuel := 48)
    rfl rfl rfl rfl (eval_symArgs3 hVal hLo hHi) (valid_i64_3 rfl hVal hLo hHi)
    (rfl : symExecTree Captured.body_5 48 (symEntry Captured.body_5 symArgs3) = some _)
    ?_
  unfold Spec.isI64 at hVal hLo hHi
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             evalBinOp_i64_gt, evalBinOp_i64_lt, truncateBitsComp_eq,
             env3, Spec.i64Val, hVal, hLo, hHi]
  refine ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => ⟨rfl, ?_⟩, fun h3 => ⟨rfl, ?_⟩⟩, fun h2 => ⟨rfl, ?_⟩⟩,
          fun h1 => ⟨rfl, ?_⟩⟩
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]
  · simp [h1, h2]
  · simp [h1]

private theorem prove_checkedAddSafe : Spec.checkedAddSafeSpec Captured.program := by
  intro a b ha hb
  refine bodyReturns_of_symExecTree
    (name := "checked_add_safe") (defId := 6) (body := Captured.body_6) (fuel := 48)
    rfl rfl rfl rfl (eval_symArgs2 ha hb) (valid_i64_2 rfl ha hb)
    (rfl : symExecTree Captured.body_6 48 (symEntry Captured.body_6 symArgs2) = some _)
    ?_
  unfold Spec.isI64 at ha hb
  have hA := i64Dec_bounds a
  have hB := i64Dec_bounds b
  rw [i64MinInt_eq, i64MaxInt_eq] at hA hB
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             evalBinOp_i64_gt, evalBinOp_i64_lt, evalBinOp_i64_le, evalBinOp_i64_ge,
             evalBinOp_i64_sub, truncateBitsComp_eq,
             trunc64_0, trunc64_i64Max, trunc64_i64Min,
             decode_i64_0, decode_i64_max, decode_i64_min,
             env2, Spec.i64Val, ha, hb]
  refine ⟨fun hNotPos => ⟨fun hNotNeg => ⟨rfl, ?_⟩, fun hNeg => ⟨rfl, ?_⟩⟩,
          fun hPos => ⟨rfl, ?_⟩⟩
  · -- b = 0
    have hB0 : Spec.i64Dec b = 0 := by
      have h1 : ¬ (0 < Spec.i64Dec b) := of_decide_eq_false hNotPos
      have h2 : ¬ (Spec.i64Dec b < 0) := of_decide_eq_false hNotNeg
      omega
    apply congrArg Val.bool
    have hLo : Spec.i64MinInt ≤ Spec.i64Dec a + Spec.i64Dec b := by rw [i64MinInt_eq]; omega
    have hHi : Spec.i64Dec a + Spec.i64Dec b ≤ Spec.i64MaxInt := by rw [i64MaxInt_eq]; omega
    rw [decide_eq_true hLo, decide_eq_true hHi]; rfl
  · -- b < 0
    have hBLt : Spec.i64Dec b < 0 := of_decide_eq_true hNeg
    have hSub : Spec.i64Dec (Spec.i64OfInt (Spec.i64MinInt - Spec.i64Dec b)) =
        Spec.i64MinInt - Spec.i64Dec b :=
      i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega)
                                (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
    rw [hSub]
    apply congrArg Val.bool
    exact decide_eq_and_decide (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
  · -- b > 0
    have hBGt : 0 < Spec.i64Dec b := of_decide_eq_true hPos
    have hSub : Spec.i64Dec (Spec.i64OfInt (Spec.i64MaxInt - Spec.i64Dec b)) =
        Spec.i64MaxInt - Spec.i64Dec b :=
      i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
                                (by rw [i64MaxInt_eq]; omega)
    rw [hSub]
    apply congrArg Val.bool
    exact decide_eq_and_decide (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)

private theorem prove_checkedSubSafe : Spec.checkedSubSafeSpec Captured.program := by
  intro a b ha hb
  refine bodyReturns_of_symExecTree
    (name := "checked_sub_safe") (defId := 7) (body := Captured.body_7) (fuel := 48)
    rfl rfl rfl rfl (eval_symArgs2 ha hb) (valid_i64_2 rfl ha hb)
    (rfl : symExecTree Captured.body_7 48 (symEntry Captured.body_7 symArgs2) = some _)
    ?_
  unfold Spec.isI64 at ha hb
  have hA := i64Dec_bounds a
  have hB := i64Dec_bounds b
  rw [i64MinInt_eq, i64MaxInt_eq] at hA hB
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             evalBinOp_i64_gt, evalBinOp_i64_lt, evalBinOp_i64_le, evalBinOp_i64_ge,
             evalBinOp_i64_add, truncateBitsComp_eq,
             trunc64_0, trunc64_i64Max, trunc64_i64Min,
             decode_i64_0, decode_i64_max, decode_i64_min,
             env2, Spec.i64Val, ha, hb]
  refine ⟨fun hNotPos => ⟨fun hNotNeg => ⟨rfl, ?_⟩, fun hNeg => ⟨rfl, ?_⟩⟩,
          fun hPos => ⟨rfl, ?_⟩⟩
  · -- b = 0
    have hB0 : Spec.i64Dec b = 0 := by
      have h1 : ¬ (0 < Spec.i64Dec b) := of_decide_eq_false hNotPos
      have h2 : ¬ (Spec.i64Dec b < 0) := of_decide_eq_false hNotNeg
      omega
    apply congrArg Val.bool
    have hLo : Spec.i64MinInt ≤ Spec.i64Dec a - Spec.i64Dec b := by rw [i64MinInt_eq]; omega
    have hHi : Spec.i64Dec a - Spec.i64Dec b ≤ Spec.i64MaxInt := by rw [i64MaxInt_eq]; omega
    rw [decide_eq_true hLo, decide_eq_true hHi]; rfl
  · -- b < 0
    have hBLt : Spec.i64Dec b < 0 := of_decide_eq_true hNeg
    have hAdd : Spec.i64Dec (Spec.i64OfInt (Spec.i64MaxInt + Spec.i64Dec b)) =
        Spec.i64MaxInt + Spec.i64Dec b :=
      i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
                                (by rw [i64MaxInt_eq]; omega)
    rw [hAdd]
    apply congrArg Val.bool
    exact decide_eq_and_decide (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
  · -- b > 0
    have hBGt : 0 < Spec.i64Dec b := of_decide_eq_true hPos
    have hAdd : Spec.i64Dec (Spec.i64OfInt (Spec.i64MinInt + Spec.i64Dec b)) =
        Spec.i64MinInt + Spec.i64Dec b :=
      i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega)
                                (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
    rw [hAdd]
    apply congrArg Val.bool
    exact decide_eq_and_decide (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)

private theorem prove_checkedDivSafe : Spec.checkedDivSafeSpec Captured.program := by
  intro a b ha hb
  refine bodyReturns_of_symExecTree
    (name := "checked_div_safe") (defId := 8) (body := Captured.body_8) (fuel := 32)
    rfl rfl rfl rfl (eval_symArgs2 ha hb) (valid_i64_2 rfl ha hb)
    (rfl : symExecTree Captured.body_8 32 (symEntry Captured.body_8 symArgs2) = some _)
    ?_
  unfold Spec.isI64 at ha hb
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             evalBinOp_i64_eq, evalBinOp_i64_ne, truncateBitsComp_eq,
             trunc64_0, trunc64_i64Min, trunc64_neg1,
             decode_i64_0, decode_i64_min, decode_i64_neg1,
             env2, Spec.i64Val, ha, hb]
  refine ⟨fun h1 => ⟨rfl, ?_⟩, fun h1 => ⟨fun h2 => ⟨rfl, ?_⟩, fun h2 => ⟨rfl, ?_⟩⟩⟩
  · simp [h1]
  · simp [h1, h2]
  · simp [h1, h2]

private theorem clamp_case_eq {sum lo hi : BitVec 128} {s : Int}
    (hLo : truncateBits .i64 lo = lo) (hHi : truncateBits .i64 hi = hi)
    (hSumEq : Spec.i64Dec sum = s)
    (hSumOf : sum = Spec.i64OfInt s)
    (hLe : ¬ (Spec.i64Dec hi < Spec.i64Dec lo)) :
    (decide (Spec.i64Dec sum < Spec.i64Dec lo) = false →
      (decide (Spec.i64Dec hi < Spec.i64Dec sum) = false →
        Spec.i64Val sum = Spec.i64Val (Spec.i64OfInt (Spec.clampMath s (Spec.i64Dec lo) (Spec.i64Dec hi)))) ∧
      (decide (Spec.i64Dec hi < Spec.i64Dec sum) = true →
        Spec.i64Val hi = Spec.i64Val (Spec.i64OfInt (Spec.clampMath s (Spec.i64Dec lo) (Spec.i64Dec hi))))) ∧
    (decide (Spec.i64Dec sum < Spec.i64Dec lo) = true →
      Spec.i64Val lo = Spec.i64Val (Spec.i64OfInt (Spec.clampMath s (Spec.i64Dec lo) (Spec.i64Dec hi)))) := by
  unfold Spec.clampMath
  rw [hSumEq]
  refine ⟨fun h1 => ⟨fun h2 => ?_, fun h2 => ?_⟩, fun h1 => ?_⟩
  · simp [hLe, h1, h2, hSumOf]
  · simp [hLe, h1, h2, i64OfInt_i64Dec hHi]
  · simp [hLe, h1, i64OfInt_i64Dec hLo]

private theorem prove_satAddBounded : Spec.satAddBoundedSpec Captured.program := by
  intro a b lo hi ha hb hLo hHi
  refine bodyReturns_of_symExecTree
    (name := "sat_add_bounded") (defId := 9) (body := Captured.body_9) (fuel := 128)
    rfl rfl rfl rfl (eval_symArgs4 ha hb hLo hHi) (valid_i64_4 rfl ha hb hLo hHi)
    (rfl : symExecTree Captured.body_9 128 (symEntry Captured.body_9 symArgs4) = some _)
    ?_
  unfold Spec.isI64 at ha hb hLo hHi
  have hAb := i64Dec_bounds a
  have hBb := i64Dec_bounds b
  have hLob := i64Dec_bounds lo
  have hHib := i64Dec_bounds hi
  rw [i64MinInt_eq, i64MaxInt_eq] at hAb hBb hLob hHib
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             evalBinOp_i64_gt, evalBinOp_i64_lt, evalBinOp_i64_add, evalBinOp_i64_sub,
             truncateBitsComp_eq, trunc64_0, trunc64_i64Max, trunc64_i64Min,
             decode_i64_0, decode_i64_max, decode_i64_min,
             env4, Spec.i64Val, ha, hb, hLo, hHi]
  refine ⟨fun hLoLeHi => ?_, fun hLoGtHi => ⟨rfl, ?_⟩⟩
  · have hLe : ¬ (Spec.i64Dec hi < Spec.i64Dec lo) := of_decide_eq_false hLoLeHi
    refine ⟨fun hNotPos => ?_, fun hPos => ?_⟩
    · refine ⟨fun hNotNeg => ?_, fun hNeg => ?_⟩
      · -- b = 0
        have hB0 : Spec.i64Dec b = 0 := by
          have h1 : ¬ (0 < Spec.i64Dec b) := of_decide_eq_false hNotPos
          have h2 : ¬ (Spec.i64Dec b < 0) := of_decide_eq_false hNotNeg
          omega
        have hSum : Spec.i64Dec (Spec.i64OfInt (Spec.i64Dec a + Spec.i64Dec b)) =
            Spec.i64Dec a + Spec.i64Dec b :=
          i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega) (by rw [i64MaxInt_eq]; omega)
        have hC := clamp_case_eq hLo hHi hSum rfl hLe
        exact ⟨fun h1 => ⟨fun h2 => ⟨rfl, hC.1 h1 |>.1 h2⟩, fun h2 => ⟨rfl, hC.1 h1 |>.2 h2⟩⟩,
               fun h1 => ⟨rfl, hC.2 h1⟩⟩
      · -- b < 0: branch a < MIN - b
        have hBLt : Spec.i64Dec b < 0 := of_decide_eq_true hNeg
        have hSub : Spec.i64Dec (Spec.i64OfInt (Spec.i64MinInt - Spec.i64Dec b)) =
            Spec.i64MinInt - Spec.i64Dec b :=
          i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega)
                                    (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
        rw [hSub]
        refine ⟨fun hNoUnder => ?_, fun hUnder => ⟨rfl, ?_⟩⟩
        · have hGe : ¬ (Spec.i64Dec a < Spec.i64MinInt - Spec.i64Dec b) := of_decide_eq_false hNoUnder
          rw [i64MinInt_eq] at hGe
          have hSum : Spec.i64Dec (Spec.i64OfInt (Spec.i64Dec a + Spec.i64Dec b)) =
              Spec.i64Dec a + Spec.i64Dec b :=
            i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega) (by rw [i64MaxInt_eq]; omega)
          have hC := clamp_case_eq hLo hHi hSum rfl hLe
          exact ⟨fun h1 => ⟨fun h2 => ⟨rfl, hC.1 h1 |>.1 h2⟩, fun h2 => ⟨rfl, hC.1 h1 |>.2 h2⟩⟩,
                 fun h1 => ⟨rfl, hC.2 h1⟩⟩
        · have hLt : Spec.i64Dec a < Spec.i64MinInt - Spec.i64Dec b := of_decide_eq_true hUnder
          rw [i64MinInt_eq] at hLt
          have hSumLtLo : Spec.i64Dec a + Spec.i64Dec b < Spec.i64Dec lo := by omega
          unfold Spec.clampMath
          simp [hLe, hSumLtLo, i64OfInt_i64Dec hLo]
    · -- b > 0: branch a > MAX - b
      have hBGt : 0 < Spec.i64Dec b := of_decide_eq_true hPos
      have hSub : Spec.i64Dec (Spec.i64OfInt (Spec.i64MaxInt - Spec.i64Dec b)) =
          Spec.i64MaxInt - Spec.i64Dec b :=
        i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
                                  (by rw [i64MaxInt_eq]; omega)
      rw [hSub]
      refine ⟨fun hNoOver => ?_, fun hOver => ⟨rfl, ?_⟩⟩
      · have hLeMax : ¬ (Spec.i64MaxInt - Spec.i64Dec b < Spec.i64Dec a) := of_decide_eq_false hNoOver
        rw [i64MaxInt_eq] at hLeMax
        refine ⟨fun _ => ?_, fun hImp => False.elim (by have hBLt : Spec.i64Dec b < 0 := of_decide_eq_true hImp; omega)⟩
        have hSum : Spec.i64Dec (Spec.i64OfInt (Spec.i64Dec a + Spec.i64Dec b)) =
            Spec.i64Dec a + Spec.i64Dec b :=
          i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega) (by rw [i64MaxInt_eq]; omega)
        have hC := clamp_case_eq hLo hHi hSum rfl hLe
        exact ⟨fun h1 => ⟨fun h2 => ⟨rfl, hC.1 h1 |>.1 h2⟩, fun h2 => ⟨rfl, hC.1 h1 |>.2 h2⟩⟩,
               fun h1 => ⟨rfl, hC.2 h1⟩⟩
      · have hGt : Spec.i64MaxInt - Spec.i64Dec b < Spec.i64Dec a := of_decide_eq_true hOver
        rw [i64MaxInt_eq] at hGt
        have hSumGtHi : Spec.i64Dec hi < Spec.i64Dec a + Spec.i64Dec b := by omega
        have hNotLtLo : ¬ (Spec.i64Dec a + Spec.i64Dec b < Spec.i64Dec lo) := by omega
        unfold Spec.clampMath
        simp [hLe, hNotLtLo, hSumGtHi, i64OfInt_i64Dec hHi]
  · -- lo > hi
    unfold Spec.clampMath
    simp [hLoGtHi, i64OfInt_i64Dec hLo]

private theorem prove_satSubBounded : Spec.satSubBoundedSpec Captured.program := by
  intro a b lo hi ha hb hLo hHi
  refine bodyReturns_of_symExecTree
    (name := "sat_sub_bounded") (defId := 10) (body := Captured.body_10) (fuel := 128)
    rfl rfl rfl rfl (eval_symArgs4 ha hb hLo hHi) (valid_i64_4 rfl ha hb hLo hHi)
    (rfl : symExecTree Captured.body_10 128 (symEntry Captured.body_10 symArgs4) = some _)
    ?_
  unfold Spec.isI64 at ha hb hLo hHi
  have hAb := i64Dec_bounds a
  have hBb := i64Dec_bounds b
  have hLob := i64Dec_bounds lo
  have hHib := i64Dec_bounds hi
  rw [i64MinInt_eq, i64MaxInt_eq] at hAb hBb hLob hHib
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
             evalBinOp_i64_gt, evalBinOp_i64_lt, evalBinOp_i64_add, evalBinOp_i64_sub,
             truncateBitsComp_eq, trunc64_0, trunc64_i64Max, trunc64_i64Min,
             decode_i64_0, decode_i64_max, decode_i64_min,
             env4, Spec.i64Val, ha, hb, hLo, hHi]
  refine ⟨fun hLoLeHi => ?_, fun hLoGtHi => ⟨rfl, ?_⟩⟩
  · have hLe : ¬ (Spec.i64Dec hi < Spec.i64Dec lo) := of_decide_eq_false hLoLeHi
    refine ⟨fun hNotPos => ?_, fun hPos => ?_⟩
    · refine ⟨fun hNotNeg => ?_, fun hNeg => ?_⟩
      · -- b = 0
        have hB0 : Spec.i64Dec b = 0 := by
          have h1 : ¬ (0 < Spec.i64Dec b) := of_decide_eq_false hNotPos
          have h2 : ¬ (Spec.i64Dec b < 0) := of_decide_eq_false hNotNeg
          omega
        have hDiff : Spec.i64Dec (Spec.i64OfInt (Spec.i64Dec a - Spec.i64Dec b)) =
            Spec.i64Dec a - Spec.i64Dec b :=
          i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega) (by rw [i64MaxInt_eq]; omega)
        have hC := clamp_case_eq hLo hHi hDiff rfl hLe
        exact ⟨fun h1 => ⟨fun h2 => ⟨rfl, hC.1 h1 |>.1 h2⟩, fun h2 => ⟨rfl, hC.1 h1 |>.2 h2⟩⟩,
               fun h1 => ⟨rfl, hC.2 h1⟩⟩
      · -- b < 0: branch a > MAX + b
        have hBLt : Spec.i64Dec b < 0 := of_decide_eq_true hNeg
        have hAdd : Spec.i64Dec (Spec.i64OfInt (Spec.i64MaxInt + Spec.i64Dec b)) =
            Spec.i64MaxInt + Spec.i64Dec b :=
          i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
                                    (by rw [i64MaxInt_eq]; omega)
        rw [hAdd]
        refine ⟨fun hNoOver => ?_, fun hOver => ⟨rfl, ?_⟩⟩
        · have hLeMax : ¬ (Spec.i64MaxInt + Spec.i64Dec b < Spec.i64Dec a) := of_decide_eq_false hNoOver
          rw [i64MaxInt_eq] at hLeMax
          have hDiff : Spec.i64Dec (Spec.i64OfInt (Spec.i64Dec a - Spec.i64Dec b)) =
              Spec.i64Dec a - Spec.i64Dec b :=
            i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega) (by rw [i64MaxInt_eq]; omega)
          have hC := clamp_case_eq hLo hHi hDiff rfl hLe
          exact ⟨fun h1 => ⟨fun h2 => ⟨rfl, hC.1 h1 |>.1 h2⟩, fun h2 => ⟨rfl, hC.1 h1 |>.2 h2⟩⟩,
                 fun h1 => ⟨rfl, hC.2 h1⟩⟩
        · have hGt : Spec.i64MaxInt + Spec.i64Dec b < Spec.i64Dec a := of_decide_eq_true hOver
          rw [i64MaxInt_eq] at hGt
          have hDiffGtHi : Spec.i64Dec hi < Spec.i64Dec a - Spec.i64Dec b := by omega
          have hNotLtLo : ¬ (Spec.i64Dec a - Spec.i64Dec b < Spec.i64Dec lo) := by omega
          unfold Spec.clampMath
          simp [hLe, hNotLtLo, hDiffGtHi, i64OfInt_i64Dec hHi]
    · -- b > 0: branch a < MIN + b
      have hBGt : 0 < Spec.i64Dec b := of_decide_eq_true hPos
      have hAdd : Spec.i64Dec (Spec.i64OfInt (Spec.i64MinInt + Spec.i64Dec b)) =
          Spec.i64MinInt + Spec.i64Dec b :=
        i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega)
                                  (by rw [i64MinInt_eq, i64MaxInt_eq]; omega)
      rw [hAdd]
      refine ⟨fun hNoUnder => ?_, fun hUnder => ⟨rfl, ?_⟩⟩
      · have hGe : ¬ (Spec.i64Dec a < Spec.i64MinInt + Spec.i64Dec b) := of_decide_eq_false hNoUnder
        rw [i64MinInt_eq] at hGe
        refine ⟨fun _ => ?_, fun hImp => False.elim (by have hBLt : Spec.i64Dec b < 0 := of_decide_eq_true hImp; omega)⟩
        have hDiff : Spec.i64Dec (Spec.i64OfInt (Spec.i64Dec a - Spec.i64Dec b)) =
            Spec.i64Dec a - Spec.i64Dec b :=
          i64Dec_i64OfInt_of_bounds (by rw [i64MinInt_eq]; omega) (by rw [i64MaxInt_eq]; omega)
        have hC := clamp_case_eq hLo hHi hDiff rfl hLe
        exact ⟨fun h1 => ⟨fun h2 => ⟨rfl, hC.1 h1 |>.1 h2⟩, fun h2 => ⟨rfl, hC.1 h1 |>.2 h2⟩⟩,
               fun h1 => ⟨rfl, hC.2 h1⟩⟩
      · have hLt : Spec.i64Dec a < Spec.i64MinInt + Spec.i64Dec b := of_decide_eq_true hUnder
        rw [i64MinInt_eq] at hLt
        have hDiffLtLo : Spec.i64Dec a - Spec.i64Dec b < Spec.i64Dec lo := by omega
        unfold Spec.clampMath
        simp [hLe, hDiffLtLo, i64OfInt_i64Dec hLo]
  · -- lo > hi
    unfold Spec.clampMath
    simp [hLoGtHi, i64OfInt_i64Dec hLo]

/-! ## Group 3: Packed 4-Slot Detour Stack & Direct MIR Round-Trip -/

private theorem decode_i32_4 : decodeScalar ⟨.i32, true, BitVec.ofNat 128 4⟩ = Int.ofNat 4 := by
  rw [decodeScalar_signed_of_lt_half (w := .i32) (by decide)]; rfl
private theorem decode_i32_19 : decodeScalar ⟨.i32, true, BitVec.ofNat 128 19⟩ = Int.ofNat 19 := by
  rw [decodeScalar_signed_of_lt_half (w := .i32) (by decide)]; rfl
private theorem decode_i32_34 : decodeScalar ⟨.i32, true, BitVec.ofNat 128 34⟩ = Int.ofNat 34 := by
  rw [decodeScalar_signed_of_lt_half (w := .i32) (by decide)]; rfl
private theorem decode_i32_49 : decodeScalar ⟨.i32, true, BitVec.ofNat 128 49⟩ = Int.ofNat 49 := by
  rw [decodeScalar_signed_of_lt_half (w := .i32) (by decide)]; rfl
private theorem trunc32_4 : truncateBits .i32 (BitVec.ofNat 128 4) = BitVec.ofNat 128 4 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_19 : truncateBits .i32 (BitVec.ofNat 128 19) = BitVec.ofNat 128 19 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_34 : truncateBits .i32 (BitVec.ofNat 128 34) = BitVec.ofNat 128 34 := by
  rw [← truncateBitsComp_eq]; rfl
private theorem trunc32_49 : truncateBits .i32 (BitVec.ofNat 128 49) = BitVec.ofNat 128 49 := by
  rw [← truncateBitsComp_eq]; rfl

private theorem const_not_15 :
    truncateBits .i64 (bvOfIntComp 128 (intNotComp (decodeScalarComp ⟨.i64, false, BitVec.ofNat 128 15⟩))) =
      Spec.u64Not (BitVec.ofNat 128 15) := by
  rw [bvOfIntComp_eq, intNotComp_eq, decodeScalarComp_eq]; rfl

private theorem const_not_shl_mask (k : Nat) (hk : k < 64)
    (hDec : decodeScalar ⟨.i32, true, BitVec.ofNat 128 k⟩ = Int.ofNat k) :
    truncateBits .i64
      (bvOfIntComp 128
        (intNotComp
          (decodeScalarComp
            ⟨.i64, false,
              truncateBits .i64
                (bvOfIntComp 128
                  (intShiftLeftComp
                    (decodeScalarComp ⟨.i64, false, BitVec.ofNat 128 32767⟩)
                    (intEmodComp
                      (decodeScalarComp ⟨.i32, true, BitVec.ofNat 128 k⟩)
                      (Int.ofNat (bitWidthComp .i64))).toNat))⟩))) =
      Spec.u64Not (Spec.u64ShlNat (BitVec.ofNat 128 32767) k) := by
  rw [bvOfIntComp_eq, intNotComp_eq, decodeScalarComp_eq, bvOfIntComp_eq,
      intShiftLeftComp_eq, decodeScalarComp_eq, intEmodComp_eq, decodeScalarComp_eq,
      bitWidthComp_eq, hDec]
  have hMod : (intEmod (Int.ofNat k) (Int.ofNat (IntWidth.bitWidth .i64))).toNat = k := by
    change (Int.ofNat (k % 64)).toNat = k
    rw [Nat.mod_eq_of_lt hk]; rfl
  rw [hMod]
  have hMask : decodeScalar ⟨.i64, false, BitVec.ofNat 128 32767⟩ =
      Int.ofNat (BitVec.ofNat 128 32767).toNat :=
    decodeScalar_unsigned_of_lt (w := .i64) (by decide)
  rw [hMask]; rfl

private theorem prove_detourPushPacked : Spec.detourPushPackedSpec Captured.program := by
  intro stack retAddr hS hR
  refine bodyReturns_of_symExecTree
    (name := "detour_push_packed") (defId := 11) (body := Captured.body_11) (fuel := 128)
    rfl rfl rfl rfl (eval_symArgsU64_2 hS hR) (valid_u64_2 rfl hS hR)
    (rfl : symExecTree Captured.body_11 128 (symEntry Captured.body_11 symArgsU64_2) = some _)
    ?_
  unfold Spec.isU64 at hS hR
  have hD := trunc_u64And stack (BitVec.ofNat 128 15)
  have hP := trunc_u64And retAddr (BitVec.ofNat 128 32767)
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval,
             evalBinOpComp_eq, evalBinOp_u64_bitAnd, evalBinOp_u64_bitOr,
             truncateBitsComp_eq, envU64_2, Spec.u64Val,
             hS, hR, trunc64_0, trunc64_1, trunc64_2, trunc64_3, trunc64_4,
             trunc64_15, trunc64_32767, trunc32_4, trunc32_19, trunc32_34, trunc32_49,
             evalBinOp_u64_eq_nat hD (by decide : 0 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 1 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 2 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 3 < Nat.pow 2 64),
             evalBinOp_u64_shl_nat hP decode_i32_4 (by decide),
             evalBinOp_u64_shl_nat hP decode_i32_19 (by decide),
             evalBinOp_u64_shl_nat hP decode_i32_34 (by decide),
             evalBinOp_u64_shl_nat hP decode_i32_49 (by decide),
             const_not_15,
             const_not_shl_mask 4 (by decide) decode_i32_4,
             const_not_shl_mask 19 (by decide) decode_i32_19,
             const_not_shl_mask 34 (by decide) decode_i32_34,
             const_not_shl_mask 49 (by decide) decode_i32_49,
             trunc_u64Not, trunc_u64And, trunc_u64Or, trunc_u64ShlNat]
  unfold Spec.detourPushMath Spec.depthMask Spec.retAddrMask
  dsimp only
  refine ⟨fun h0 => ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => ⟨rfl, ?_⟩, fun h3 => ⟨rfl, ?_⟩⟩,
          fun h2 => ⟨rfl, ?_⟩⟩, fun h1 => ⟨rfl, ?_⟩⟩, fun h0 => ⟨rfl, ?_⟩⟩
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2, h3]
  · simp [h0, h1, h2]
  · simp [h0, h1]
  · simp [h0]

private theorem prove_detourTopPacked : Spec.detourTopPackedSpec Captured.program := by
  intro stack hS
  refine bodyReturns_of_symExecTree
    (name := "detour_top_packed") (defId := 12) (body := Captured.body_12) (fuel := 96)
    rfl rfl rfl rfl (eval_symArgsU64_1 hS) (valid_u64_1 rfl hS)
    (rfl : symExecTree Captured.body_12 96 (symEntry Captured.body_12 symArgsU64_1) = some _)
    ?_
  unfold Spec.isU64 at hS
  have hD := trunc_u64And stack (BitVec.ofNat 128 15)
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval,
             evalBinOpComp_eq, evalBinOp_u64_bitAnd,
             truncateBitsComp_eq, envU64_1, Spec.u64Val,
             hS, trunc64_0, trunc64_1, trunc64_2, trunc64_3, trunc64_4,
             trunc64_15, trunc64_32767, trunc32_4, trunc32_19, trunc32_34, trunc32_49,
             evalBinOp_u64_eq_nat hD (by decide : 1 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 2 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 3 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 4 < Nat.pow 2 64),
             evalBinOp_u64_shr_nat hS decode_i32_4 (by decide),
             evalBinOp_u64_shr_nat hS decode_i32_19 (by decide),
             evalBinOp_u64_shr_nat hS decode_i32_34 (by decide),
             evalBinOp_u64_shr_nat hS decode_i32_49 (by decide),
             trunc_u64ShrNat]
  unfold Spec.detourTopMath Spec.depthMask Spec.retAddrMask
  dsimp only
  refine ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => ⟨fun h4 => ⟨rfl, ?_⟩, fun h4 => ⟨rfl, ?_⟩⟩,
          fun h3 => ⟨rfl, ?_⟩⟩, fun h2 => ⟨rfl, ?_⟩⟩, fun h1 => ⟨rfl, ?_⟩⟩
  · simp [h1, h2, h3, h4]
  · simp [h1, h2, h3, h4]
  · simp [h1, h2, h3]
  · simp [h1, h2]
  · simp [h1]

private theorem prove_detourPopPacked : Spec.detourPopPackedSpec Captured.program := by
  intro stack hS
  refine bodyReturns_of_symExecTree
    (name := "detour_pop_packed") (defId := 13) (body := Captured.body_13) (fuel := 128)
    rfl rfl rfl rfl (eval_symArgsU64_1 hS) (valid_u64_1 rfl hS)
    (rfl : symExecTree Captured.body_13 128 (symEntry Captured.body_13 symArgsU64_1) = some _)
    ?_
  unfold Spec.isU64 at hS
  have hD := trunc_u64And stack (BitVec.ofNat 128 15)
  dsimp only [SymTreeHolds]
  simp only [condsHold, SymVal.eval, SymBool.eval, SymScalar.eval,
             evalBinOpComp_eq, evalBinOp_u64_bitAnd, evalBinOp_u64_bitOr,
             truncateBitsComp_eq, envU64_1, Spec.u64Val,
             hS, trunc64_0, trunc64_1, trunc64_2, trunc64_3, trunc64_4,
             trunc64_15, trunc64_32767, trunc32_4, trunc32_19, trunc32_34, trunc32_49,
             evalBinOp_u64_eq_nat hD (by decide : 1 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 2 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 3 < Nat.pow 2 64),
             evalBinOp_u64_eq_nat hD (by decide : 4 < Nat.pow 2 64),
             const_not_15,
             const_not_shl_mask 4 (by decide) decode_i32_4,
             const_not_shl_mask 19 (by decide) decode_i32_19,
             const_not_shl_mask 34 (by decide) decode_i32_34,
             const_not_shl_mask 49 (by decide) decode_i32_49,
             trunc_u64Not, trunc_u64And]
  unfold Spec.detourPopMath Spec.depthMask Spec.retAddrMask
  dsimp only
  refine ⟨fun h1 => ⟨fun h2 => ⟨fun h3 => ⟨fun h4 => ⟨rfl, ?_⟩, fun h4 => ⟨rfl, ?_⟩⟩,
          fun h3 => ⟨rfl, ?_⟩⟩, fun h2 => ⟨rfl, ?_⟩⟩, fun h1 => ⟨rfl, ?_⟩⟩
  · simp [h1, h2, h3, h4]
  · simp [h1, h2, h3, h4]
  · simp [h1, h2, h3]
  · simp [h1, h2]
  · simp [h1]

/-! ### Bitwise Extensionality for Direct MIR Detour Round-Trip -/

private theorem testBit_u64_of_ge {x : BitVec 128} (hx : truncateBits .i64 x = x) {i : Nat}
    (hi : 64 ≤ i) : Nat.testBit x.toNat i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (toNat_lt_u64 hx) (Nat.pow_le_pow_right (by decide) hi))

private theorem testBit_u64And (a b : BitVec 128) (i : Nat) :
    Nat.testBit (Spec.u64And a b).toNat i =
      (decide (i < 64) && Nat.testBit a.toNat i && Nat.testBit b.toNat i) := by
  unfold Spec.u64And bvAnd
  rw [toNat_truncateBits, bv128_toNat_ofNat, mod128_mod64]
  change ((a.toNat &&& b.toNat) % 2 ^ 64).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and]
  cases decide (i < 64) <;> simp

private theorem testBit_u64Or (a b : BitVec 128) (i : Nat) :
    Nat.testBit (Spec.u64Or a b).toNat i =
      (decide (i < 64) && (Nat.testBit a.toNat i || Nat.testBit b.toNat i)) := by
  unfold Spec.u64Or bvOr
  rw [toNat_truncateBits, bv128_toNat_ofNat, mod128_mod64]
  change ((a.toNat ||| b.toNat) % 2 ^ 64).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_or]

private theorem testBit_two_mul_sub_one_zero (p x : Nat) (hp : 0 < p) (hx : x < 2 * p) :
    ((2 * p - 1 - x) % 2 == 1) = !(x % 2 == 1) := by
  cases hMod : x % 2 with
  | zero =>
    have : (2 * p - 1 - x) % 2 = 1 := by omega
    simp [this]
  | succ r =>
    have hr : r = 0 := by omega
    subst hr
    have : (2 * p - 1 - x) % 2 = 0 := by omega
    simp [this]

private theorem two_mul_sub_one_div_two (p x : Nat) (hp : 0 < p) (hx : x < 2 * p) :
    (2 * p - 1 - x) / 2 = p - 1 - x / 2 := by omega

private theorem div_two_lt_of_lt_two_mul (p x : Nat) (hx : x < 2 * p) : x / 2 < p := by omega

private theorem testBit_two_pow_sub_one_sub :
    ∀ (k x i : Nat), x < 2 ^ k → i < k →
      Nat.testBit (2 ^ k - 1 - x) i = !Nat.testBit x i
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, x, 0, hx, _ => by
    rw [Nat.testBit_zero, Nat.testBit_zero]
    have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hPow] at hx ⊢
    exact testBit_two_mul_sub_one_zero (2 ^ k) x (Nat.two_pow_pos k) hx
  | k + 1, x, i + 1, hx, hi => by
    rw [Nat.testBit_succ, Nat.testBit_succ]
    have hPow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hPow] at hx ⊢
    rw [two_mul_sub_one_div_two (2 ^ k) x (Nat.two_pow_pos k) hx]
    exact testBit_two_pow_sub_one_sub k (x / 2) i (div_two_lt_of_lt_two_mul (2 ^ k) x hx)
      (Nat.lt_of_succ_lt_succ hi)

private theorem testBit_u64Not {x : BitVec 128} (hx : truncateBits .i64 x = x) (i : Nat) :
    Nat.testBit (Spec.u64Not x).toNat i = (decide (i < 64) && !(Nat.testBit x.toNat i)) := by
  have hLt := toNat_lt_u64 hx
  have hToNat : (Spec.u64Not x).toNat = 2 ^ 64 - 1 - x.toNat := by
    unfold Spec.u64Not
    rw [decodeScalar_unsigned_of_lt hLt]
    dsimp only [intNot]
    rw [toNat_truncateBits]; unfold bvOfInt intEmod; rw [bv128_toNat_ofNat]
    have hx128 : x.toNat < Nat.pow 2 128 := Nat.lt_trans hLt (by decide)
    have hSub : (Int.subNatNat (Nat.pow 2 128) (Nat.succ (Nat.mod x.toNat (Nat.pow 2 128)))).toNat =
        Nat.pow 2 128 - (x.toNat + 1) := by
      rw [nat_mod_lt_eq hx128, Int.subNatNat_eq_coe]
      have : x.toNat + 1 ≤ Nat.pow 2 128 := Nat.succ_le_of_lt hx128
      omega
    change Nat.mod (Nat.mod (Int.subNatNat (Nat.pow 2 128) (Nat.succ (Nat.mod x.toNat (Nat.pow 2 128)))).toNat (Nat.pow 2 128)) (Nat.pow 2 64) = _
    rw [hSub]
    have hSubLt : Nat.pow 2 128 - (x.toNat + 1) < Nat.pow 2 128 := by
      have : 0 < x.toNat + 1 := Nat.succ_pos _; have : x.toNat + 1 ≤ Nat.pow 2 128 := Nat.succ_le_of_lt hx128; omega
    rw [nat_mod_lt_eq hSubLt]
    have hPow : Nat.pow 2 128 = Nat.pow 2 64 * Nat.pow 2 64 := by decide
    rw [hPow]
    have h64 : Nat.pow 2 64 = 18446744073709551616 := by decide
    have h64' : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    rw [h64] at hLt ⊢
    rw [h64']
    change (18446744073709551616 * 18446744073709551616 - (x.toNat + 1)) % 18446744073709551616 =
      18446744073709551616 - 1 - x.toNat
    omega
  rw [hToNat]
  cases hi : decide (i < 64) with
  | true =>
    have hiLt : i < 64 := of_decide_eq_true hi
    rw [Bool.true_and]
    exact testBit_two_pow_sub_one_sub 64 x.toNat i hLt hiLt
  | false =>
    have hiGe : 64 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hi)
    rw [Bool.false_and]
    have hPos : 0 < 2 ^ 64 := Nat.two_pow_pos 64
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) hiGe))

private theorem testBit_u64ShlNat (x : BitVec 128) (n i : Nat) :
    Nat.testBit (Spec.u64ShlNat x n).toNat i =
      (decide (i < 64) && decide (n ≤ i) && Nat.testBit x.toNat (i - n)) := by
  unfold Spec.u64ShlNat intShiftLeft bvOfInt intEmod
  rw [toNat_truncateBits, bv128_toNat_ofNat]
  dsimp only [Int.natAbs, Int.toNat]
  rw [mod128_mod128_mod64]
  change ((x.toNat <<< n) % 2 ^ 64).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  cases decide (i < 64) <;> simp

private theorem testBit_u64ShrNat (x : BitVec 128) (n i : Nat) :
    Nat.testBit (Spec.u64ShrNat x n).toNat i =
      (decide (i < 64) && Nat.testBit x.toNat (n + i)) := by
  unfold Spec.u64ShrNat intShiftRight bvOfInt intEmod
  rw [toNat_truncateBits, bv128_toNat_ofNat]
  dsimp only [Int.natAbs, Int.toNat]
  rw [mod128_mod128_mod64]
  change ((x.toNat >>> n) % 2 ^ 64).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private theorem testBit_retAddrMask (i : Nat) :
    Nat.testBit Spec.retAddrMask.toNat i = decide (i < 15) := by
  change Nat.testBit (Nat.pow 2 15 - 1) i = decide (i < 15)
  exact Nat.testBit_two_pow_sub_one 15 i

private theorem testBit_depthMask (i : Nat) :
    Nat.testBit Spec.depthMask.toNat i = decide (i < 4) := by
  change Nat.testBit (Nat.pow 2 4 - 1) i = decide (i < 4)
  exact Nat.testBit_two_pow_sub_one 4 i

private theorem detour_push_depth_slot {stack retAddr : BitVec 128}
    {shift newDepth : Nat} (hShift : shift = 4 ∨ shift = 19 ∨ shift = 34 ∨ shift = 49)
    (hDepthLt : newDepth < 16) :
    let payload := Spec.u64And retAddr Spec.retAddrMask
    let pushed :=
      Spec.u64Or (Spec.u64Or
        (Spec.u64And (Spec.u64And stack (Spec.u64Not (Spec.u64ShlNat Spec.retAddrMask shift)))
          (Spec.u64Not Spec.depthMask))
        (Spec.u64ShlNat payload shift)) (BitVec.ofNat 128 newDepth)
    (Spec.u64And pushed Spec.depthMask).toNat = newDepth ∧
    Spec.u64And (Spec.u64ShrNat pushed shift) Spec.retAddrMask = payload := by
  intro payload pushed
  have hNewLt : newDepth < Nat.pow 2 4 := hDepthLt
  have hNewToNat : (BitVec.ofNat 128 newDepth).toNat = newDepth := by
    rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hDepthLt (by decide))]
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_u64And, testBit_depthMask]
    dsimp only [pushed]
    rw [testBit_u64Or, testBit_u64Or, testBit_u64And, testBit_u64Not trunc_depthMask,
        testBit_depthMask, testBit_u64ShlNat, hNewToNat]
    cases hi : decide (i < 4) with
    | true =>
      have hi4 : i < 4 := of_decide_eq_true hi
      have hi64 : i < 64 := by omega
      have hNotShift : ¬ (shift ≤ i) := by omega
      simp [hi64, hNotShift]
    | false =>
      have hiGe : 4 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hi)
      have hNewF : Nat.testBit newDepth i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hNewLt (Nat.pow_le_pow_right (by decide) hiGe))
      simp [hNewF]
  · apply bv128_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro i
    rw [testBit_u64And, testBit_u64ShrNat, testBit_retAddrMask]
    dsimp only [pushed]
    rw [testBit_u64Or, testBit_u64Or, testBit_u64And, testBit_u64And,
        testBit_u64Not (trunc_u64ShlNat _ _), testBit_u64ShlNat, testBit_u64ShlNat,
        testBit_retAddrMask, hNewToNat]
    dsimp only [payload]
    rw [testBit_u64And, testBit_retAddrMask]
    cases hi : decide (i < 15) with
    | true =>
      have hi15 : i < 15 := of_decide_eq_true hi
      have hi64 : i < 64 := by omega
      have hsi64 : shift + i < 64 := by omega
      have hSub : shift + i - shift = i := by omega
      have hLe : shift ≤ shift + i := by omega
      have hNewF : Nat.testBit newDepth (shift + i) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hNewLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      rw [testBit_u64And, testBit_retAddrMask]
      simp [hi15, hi64, hsi64, hSub, hLe, hNewF]
    | false =>
      rw [testBit_u64And, testBit_retAddrMask]
      simp [hi]

private theorem detour_pop_push_slot {stack retAddr : BitVec 128}
    (hS : truncateBits .i64 stack = stack)
    {shift oldDepth newDepth : Nat}
    (hShift : shift = 4 ∨ shift = 19 ∨ shift = 34 ∨ shift = 49)
    (hOldDepth : (Spec.u64And stack Spec.depthMask).toNat = oldDepth)
    (hClear : Spec.u64And stack (Spec.u64ShlNat Spec.retAddrMask shift) = BitVec.ofNat 128 0)
    (hNewLt : newDepth < 16) :
    let payload := Spec.u64And retAddr Spec.retAddrMask
    let pushed :=
      Spec.u64Or (Spec.u64Or
        (Spec.u64And (Spec.u64And stack (Spec.u64Not (Spec.u64ShlNat Spec.retAddrMask shift)))
          (Spec.u64Not Spec.depthMask))
        (Spec.u64ShlNat payload shift)) (BitVec.ofNat 128 newDepth)
    Spec.u64Or (Spec.u64And (Spec.u64And pushed (Spec.u64Not (Spec.u64ShlNat Spec.retAddrMask shift)))
      (Spec.u64Not Spec.depthMask)) (BitVec.ofNat 128 oldDepth) = stack := by
  intro payload pushed
  have hOldLt : oldDepth < 16 := by
    rw [← hOldDepth]
    unfold Spec.u64And bvAnd
    rw [toNat_truncateBits, bv128_toNat_ofNat, mod128_mod64]
    have hAnd : Nat.land stack.toNat Spec.depthMask.toNat = stack.toNat % 2 ^ 4 :=
      Nat.and_two_pow_sub_one_eq_mod stack.toNat 4
    rw [hAnd]
    have hLt16 : stack.toNat % 2 ^ 4 < 16 := Nat.mod_lt stack.toNat (by decide)
    have hLt64 : stack.toNat % 2 ^ 4 < 2 ^ 64 := Nat.lt_trans hLt16 (by decide)
    rw [Nat.mod_eq_of_lt hLt64]
    exact hLt16
  have hOldToNat : (BitVec.ofNat 128 oldDepth).toNat = oldDepth := by
    rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hOldLt (by decide))]
  have hNewToNat : (BitVec.ofNat 128 newDepth).toNat = newDepth := by
    rw [bv128_toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hNewLt (by decide))]
  apply bv128_eq_of_toNat; apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_u64Or, testBit_u64And, testBit_u64And,
      testBit_u64Not (trunc_u64ShlNat _ _), testBit_u64Not trunc_depthMask,
      testBit_u64ShlNat, testBit_retAddrMask, testBit_depthMask, hOldToNat]
  dsimp only [pushed]
  rw [testBit_u64Or, testBit_u64Or, testBit_u64And, testBit_u64And,
      testBit_u64Not (trunc_u64ShlNat _ _), testBit_u64Not trunc_depthMask,
      testBit_u64ShlNat, testBit_u64ShlNat, testBit_retAddrMask, testBit_depthMask, hNewToNat]
  cases hi64 : decide (i < 64) with
  | false =>
    have hGe : 64 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hi64)
    rw [testBit_u64_of_ge hS hGe]; simp
  | true =>
    have hiLt64 : i < 64 := of_decide_eq_true hi64
    cases hi4 : decide (i < 4) with
    | true =>
      have hiLt4 : i < 4 := of_decide_eq_true hi4
      have hOldBit : Nat.testBit oldDepth i = Nat.testBit stack.toNat i := by
        rw [← hOldDepth, testBit_u64And, testBit_depthMask]
        simp [hiLt64, hiLt4]
      simp [hOldBit]
    | false =>
      have hiGe4 : 4 ≤ i := Nat.le_of_not_lt (of_decide_eq_false hi4)
      have hOldF : Nat.testBit oldDepth i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hOldLt (Nat.pow_le_pow_right (by decide : 0 < 2) hiGe4))
      have hNewF : Nat.testBit newDepth i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hNewLt (Nat.pow_le_pow_right (by decide : 0 < 2) hiGe4))
      cases h1 : decide (shift ≤ i) with
      | false =>
        simp [hOldF, hNewF]
      | true =>
        cases h2 : decide (i - shift < 15) with
        | false =>
          have hPayF : payload.toNat.testBit (i - shift) = false := by
            dsimp only [payload]; rw [testBit_u64And, testBit_retAddrMask]; simp [h2]
          simp [hOldF, hNewF, hPayF]
        | true =>
          have h1' : shift ≤ i := of_decide_eq_true h1
          have h2' : i - shift < 15 := of_decide_eq_true h2
          have hClearBit := congrArg (fun bv => Nat.testBit bv.toNat i) hClear
          rw [testBit_u64And, testBit_u64ShlNat, testBit_retAddrMask] at hClearBit
          have hZeroBit : Nat.testBit (BitVec.ofNat 128 0).toNat i = false := by
            change Nat.testBit 0 i = false; exact Nat.zero_testBit i
          rw [hZeroBit] at hClearBit
          simp [hiLt64, h1', h2'] at hClearBit
          simp [hOldF, hClearBit]

private theorem detourPushMath_isU64 (stack retAddr : BitVec 128) (hS : Spec.isU64 stack) :
    Spec.isU64 (Spec.detourPushMath stack retAddr) := by
  unfold Spec.detourPushMath Spec.isU64
  dsimp only
  cases ((Spec.u64And stack Spec.depthMask).toNat == 0)
  · cases ((Spec.u64And stack Spec.depthMask).toNat == 1)
    · cases ((Spec.u64And stack Spec.depthMask).toNat == 2)
      · cases ((Spec.u64And stack Spec.depthMask).toNat == 3)
        · exact hS
        · exact trunc_u64Or _ _
      · exact trunc_u64Or _ _
    · exact trunc_u64Or _ _
  · exact trunc_u64Or _ _

private theorem prove_detourMirRoundTrip : Spec.detourMirRoundTripSpec Captured.program := by
  intro stack retAddr hS hR hClear
  have hPushedU64 : Spec.isU64 (Spec.detourPushMath stack retAddr) :=
    detourPushMath_isU64 stack retAddr hS
  refine ⟨Spec.detourPushMath stack retAddr, hPushedU64,
          prove_detourPushPacked stack retAddr hS hR, ?_, ?_⟩
  · -- top(push(stack, retAddr)) = retAddr & 0x7FFF
    have hTop := prove_detourTopPacked (Spec.detourPushMath stack retAddr) hPushedU64
    have hTopEq : Spec.detourTopMath (Spec.detourPushMath stack retAddr) =
        Spec.u64And retAddr Spec.retAddrMask := by
      match hClear with
      | .inl ⟨hD, _⟩ =>
        have ⟨hNewD, hTopVal⟩ := detour_push_depth_slot (stack := stack) (retAddr := retAddr)
            (shift := 4) (newDepth := 1) (Or.inl rfl) (by decide)
        unfold Spec.detourPushMath; simp [hD]
        unfold Spec.detourTopMath; simp [hNewD, hTopVal]
      | .inr (.inl ⟨hD, _⟩) =>
        have ⟨hNewD, hTopVal⟩ := detour_push_depth_slot (stack := stack) (retAddr := retAddr)
            (shift := 19) (newDepth := 2) (Or.inr (Or.inl rfl)) (by decide)
        unfold Spec.detourPushMath; simp [hD]
        unfold Spec.detourTopMath; simp [hNewD, hTopVal]
      | .inr (.inr (.inl ⟨hD, _⟩)) =>
        have ⟨hNewD, hTopVal⟩ := detour_push_depth_slot (stack := stack) (retAddr := retAddr)
            (shift := 34) (newDepth := 3) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
        unfold Spec.detourPushMath; simp [hD]
        unfold Spec.detourTopMath; simp [hNewD, hTopVal]
      | .inr (.inr (.inr ⟨hD, _⟩)) =>
        have ⟨hNewD, hTopVal⟩ := detour_push_depth_slot (stack := stack) (retAddr := retAddr)
            (shift := 49) (newDepth := 4) (Or.inr (Or.inr (Or.inr rfl))) (by decide)
        unfold Spec.detourPushMath; simp [hD]
        unfold Spec.detourTopMath; simp [hNewD, hTopVal]
    rw [hTopEq] at hTop
    exact hTop
  · -- pop(push(stack, retAddr)) = stack
    have hPop := prove_detourPopPacked (Spec.detourPushMath stack retAddr) hPushedU64
    have hPopEq : Spec.detourPopMath (Spec.detourPushMath stack retAddr) = stack := by
      match hClear with
      | .inl ⟨hD, hC⟩ =>
        have ⟨hNewD, _⟩ := detour_push_depth_slot (stack := stack) (retAddr := retAddr)
            (shift := 4) (newDepth := 1) (Or.inl rfl) (by decide)
        have hPopVal := detour_pop_push_slot hS (retAddr := retAddr)
            (shift := 4) (oldDepth := 0) (newDepth := 1) (Or.inl rfl) hD hC (by decide)
        unfold Spec.detourPushMath; simp [hD]
        unfold Spec.detourPopMath; simp [hNewD, hPopVal]
      | .inr (.inl ⟨hD, hC⟩) =>
        have ⟨hNewD, _⟩ := detour_push_depth_slot (stack := stack) (retAddr := retAddr)
            (shift := 19) (newDepth := 2) (Or.inr (Or.inl rfl)) (by decide)
        have hPopVal := detour_pop_push_slot hS (retAddr := retAddr)
            (shift := 19) (oldDepth := 1) (newDepth := 2) (Or.inr (Or.inl rfl)) hD hC (by decide)
        unfold Spec.detourPushMath; simp [hD]
        unfold Spec.detourPopMath; simp [hNewD, hPopVal]
      | .inr (.inr (.inl ⟨hD, hC⟩)) =>
        have ⟨hNewD, _⟩ := detour_push_depth_slot (stack := stack) (retAddr := retAddr)
            (shift := 34) (newDepth := 3) (Or.inr (Or.inr (Or.inl rfl))) (by decide)
        have hPopVal := detour_pop_push_slot hS (retAddr := retAddr)
            (shift := 34) (oldDepth := 2) (newDepth := 3) (Or.inr (Or.inr (Or.inl rfl))) hD hC (by decide)
        unfold Spec.detourPushMath; simp [hD]
        unfold Spec.detourPopMath; simp [hNewD, hPopVal]
      | .inr (.inr (.inr ⟨hD, hC⟩)) =>
        have ⟨hNewD, _⟩ := detour_push_depth_slot (stack := stack) (retAddr := retAddr)
            (shift := 49) (newDepth := 4) (Or.inr (Or.inr (Or.inr rfl))) (by decide)
        have hPopVal := detour_pop_push_slot hS (retAddr := retAddr)
            (shift := 49) (oldDepth := 3) (newDepth := 4) (Or.inr (Or.inr (Or.inr rfl))) hD hC (by decide)
        unfold Spec.detourPushMath; simp [hD]
        unfold Spec.detourPopMath; simp [hNewD, hPopVal]
    rw [hPopEq] at hPop
    exact hPop

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, verified_all_bodies, ?_⟩
  exact ⟨prove_bitsetBit, prove_bitsetContains, prove_bitsetInsert, prove_bitsetRemove,
         prove_inBounds, prove_clampI64, prove_checkedAddSafe, prove_checkedSubSafe,
         prove_checkedDivSafe, prove_satAddBounded, prove_satSubBounded,
         prove_detourPushPacked, prove_detourTopPacked, prove_detourPopPacked,
         prove_navCanStep, prove_detourMirRoundTrip⟩

end Proof
