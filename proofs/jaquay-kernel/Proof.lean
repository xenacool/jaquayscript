module
prelude
public import Expected
import Anneal.MirWp
import Anneal.AiPcc.MirPcc
import Anneal.MirSymExec

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp Anneal.AiPcc Anneal.AiPcc.AutoProve Anneal.MirTotal Anneal.MirSymExec

set_option maxHeartbeats 2000000

/-!
# Official Google Anneal Proof for `jaquay-kernel` (`v1.rs` — 9 Core Straight-Line Primitives)

1. Discharges `BodyVerified` (universal MIR fault-freedom across ALL valid inputs)
   for all 9 selected bodies via `Anneal.AiPcc.AutoProve.bodyVerified_of_autoVerifyAcyclic`.
2. Discharges universal (`∀`) functional correctness specs across ALL `u64` inputs
   for all 9 primitives via forced symbolic execution (`Anneal.MirSymExec.symRunSteps_entry_behavior`).
-/

private theorem verified_all_bodies :
    ∀ id body,
      Trusted.MirSemantics.getElem? Captured.program.bodies id = some body →
      BodyVerified Captured.program id body (fun _ => True) := by
  intro id body found
  match id with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      have same : _ = body := Option.some.inj found
      subst body
      exact bodyVerified_of_autoVerifyAcyclic found rfl rfl
  | _ + 9 => cases found

private theorem valid_u64_1 {body : Body} {a : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false])
    (ha : Spec.isU64 a) :
    ValidEntryArgs body [Spec.u64Val a] := by
  unfold ValidEntryArgs
  rw [hArgTys]
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, rfl⟩

private theorem valid_u64_2 {body : Body} {a b : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i64 false])
    (ha : Spec.isU64 a) (hb : Spec.isU64 b) :
    ValidEntryArgs body [Spec.u64Val a, Spec.u64Val b] := by
  unfold ValidEntryArgs
  rw [hArgTys]
  rw [checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b, rfl, hb⟩, rfl⟩

private theorem valid_u64_3 {body : Body} {a b c : BitVec 128}
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i64 false, .int .i64 false])
    (ha : Spec.isU64 a) (hb : Spec.isU64 b) (hc : Spec.isU64 c) :
    ValidEntryArgs body [Spec.u64Val a, Spec.u64Val b, Spec.u64Val c] := by
  unfold ValidEntryArgs
  rw [hArgTys]
  rw [checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨a, rfl, ha⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  refine ⟨_, _, rfl, checkVal_int_iff.mpr ⟨b, rfl, hb⟩, ?_⟩
  rw [checkArgsMatch_cons_iff]
  exact ⟨_, _, rfl, checkVal_int_iff.mpr ⟨c, rfl, hc⟩, rfl⟩

private def env1 (a : BitVec 128) : SymEnv := fun _ => Spec.u64Val a

private def env2 (a b : BitVec 128) : SymEnv
  | 0 => Spec.u64Val a
  | _ => Spec.u64Val b

private def env3 (a b c : BitVec 128) : SymEnv
  | 0 => Spec.u64Val a
  | 1 => Spec.u64Val b
  | _ => Spec.u64Val c

private def symArgs1 : List SymVal := [.scalar (.var 0 .i64 false)]
private def symArgs2 : List SymVal := [.scalar (.var 0 .i64 false), .scalar (.var 1 .i64 false)]
private def symArgs3 : List SymVal :=
  [.scalar (.var 0 .i64 false), .scalar (.var 1 .i64 false), .scalar (.var 2 .i64 false)]

private theorem eval_symArgs1 {a : BitVec 128} (ha : Spec.isU64 a) :
    symArgs1.map (SymVal.eval (env1 a)) = [Spec.u64Val a] := by
  simp [symArgs1, SymVal.eval, SymScalar.eval, env1, Spec.u64Val, truncateBitsComp_eq]
  exact ha

private theorem eval_symArgs2 {a b : BitVec 128} (ha : Spec.isU64 a) (hb : Spec.isU64 b) :
    symArgs2.map (SymVal.eval (env2 a b)) = [Spec.u64Val a, Spec.u64Val b] := by
  simp [symArgs2, SymVal.eval, SymScalar.eval, env2, Spec.u64Val, truncateBitsComp_eq]
  exact ⟨ha, hb⟩

private theorem eval_symArgs3 {a b c : BitVec 128}
    (ha : Spec.isU64 a) (hb : Spec.isU64 b) (hc : Spec.isU64 c) :
    symArgs3.map (SymVal.eval (env3 a b c)) = [Spec.u64Val a, Spec.u64Val b, Spec.u64Val c] := by
  simp [symArgs3, SymVal.eval, SymScalar.eval, env3, Spec.u64Val, truncateBitsComp_eq]
  exact ⟨ha, hb, hc⟩

private theorem sym_u64_1_ok {name : String} {defId : DefId} {body : Body}
    {outSym : SymVal}
    (hFind : Spec.findBodyIdx Captured.program name = some defId)
    (hGet : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmitted Captured.program body = true)
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false])
    (hNoCall : bodyHasAnyCall body = false)
    (hRun : symRunSteps body 16 (symEntry body symArgs1) = .ret outSym)
    (a : BitVec 128) (ha : Spec.isU64 a)
    {ret : Val} (hOut : outSym.eval (env1 a) = ret) :
    Spec.bodyReturns Captured.program name [Spec.u64Val a] ret := by
  unfold Spec.bodyReturns
  rw [hFind]
  have hMap := eval_symArgs1 ha
  have hValid : ValidEntryArgs body (symArgs1.map (SymVal.eval (env1 a))) := by
    rw [hMap]; exact valid_u64_1 hArgTys ha
  have hRes := symRunSteps_entry_behavior hGet hAdm (env1 a) hValid hRun hNoCall
  rw [hMap, hOut] at hRes
  exact ⟨hRes.2.2.2.2, hRes.2.2.2.1, hRes.2.2.1⟩

private theorem sym_u64_2_ok {name : String} {defId : DefId} {body : Body}
    {outSym : SymVal}
    (hFind : Spec.findBodyIdx Captured.program name = some defId)
    (hGet : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmitted Captured.program body = true)
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i64 false])
    (hNoCall : bodyHasAnyCall body = false)
    (hRun : symRunSteps body 16 (symEntry body symArgs2) = .ret outSym)
    (a b : BitVec 128) (ha : Spec.isU64 a) (hb : Spec.isU64 b)
    {ret : Val} (hOut : outSym.eval (env2 a b) = ret) :
    Spec.bodyReturns Captured.program name [Spec.u64Val a, Spec.u64Val b] ret := by
  unfold Spec.bodyReturns
  rw [hFind]
  have hMap := eval_symArgs2 ha hb
  have hValid : ValidEntryArgs body (symArgs2.map (SymVal.eval (env2 a b))) := by
    rw [hMap]; exact valid_u64_2 hArgTys ha hb
  have hRes := symRunSteps_entry_behavior hGet hAdm (env2 a b) hValid hRun hNoCall
  rw [hMap, hOut] at hRes
  exact ⟨hRes.2.2.2.2, hRes.2.2.2.1, hRes.2.2.1⟩

private theorem sym_u64_3_ok {name : String} {defId : DefId} {body : Body}
    {outSym : SymVal}
    (hFind : Spec.findBodyIdx Captured.program name = some defId)
    (hGet : Trusted.MirSemantics.getElem? Captured.program.bodies defId = some body)
    (hAdm : BodyStaticAdmitted Captured.program body = true)
    (hArgTys : (body.locals.drop 1).take body.argumentCount = [.int .i64 false, .int .i64 false, .int .i64 false])
    (hNoCall : bodyHasAnyCall body = false)
    (hRun : symRunSteps body 32 (symEntry body symArgs3) = .ret outSym)
    (a b c : BitVec 128) (ha : Spec.isU64 a) (hb : Spec.isU64 b) (hc : Spec.isU64 c)
    {ret : Val} (hOut : outSym.eval (env3 a b c) = ret) :
    Spec.bodyReturns Captured.program name [Spec.u64Val a, Spec.u64Val b, Spec.u64Val c] ret := by
  unfold Spec.bodyReturns
  rw [hFind]
  have hMap := eval_symArgs3 ha hb hc
  have hValid : ValidEntryArgs body (symArgs3.map (SymVal.eval (env3 a b c))) := by
    rw [hMap]; exact valid_u64_3 hArgTys ha hb hc
  have hRes := symRunSteps_entry_behavior hGet hAdm (env3 a b c) hValid hRun hNoCall
  rw [hMap, hOut] at hRes
  exact ⟨hRes.2.2.2.2, hRes.2.2.2.1, hRes.2.2.1⟩

private theorem trunc64_0 : truncateBits .i64 (BitVec.ofNat 128 0) = BitVec.ofNat 128 0 := by
  rw [← truncateBitsComp_eq]; rfl

private theorem trunc64_4 : truncateBits .i64 (BitVec.ofNat 128 4) = BitVec.ofNat 128 4 := by
  rw [← truncateBitsComp_eq]; rfl

private theorem trunc64_15 : truncateBits .i64 (BitVec.ofNat 128 15) = BitVec.ofNat 128 15 := by
  rw [← truncateBitsComp_eq]; rfl

private theorem trunc_u64Or (x y : BitVec 128) :
    truncateBits .i64 (Spec.u64Or x y) = Spec.u64Or x y := truncateBits_idem .i64 _

private theorem trunc_u64And (x y : BitVec 128) :
    truncateBits .i64 (Spec.u64And x y) = Spec.u64And x y := truncateBits_idem .i64 _

private theorem trunc_u64Xor (x y : BitVec 128) :
    truncateBits .i64 (Spec.u64Xor x y) = Spec.u64Xor x y := truncateBits_idem .i64 _

private theorem trunc_u64Not (x : BitVec 128) :
    truncateBits .i64 (Spec.u64Not x) = Spec.u64Not x := truncateBits_idem .i64 _

private theorem evalBinOp_u64_bitOr (x y : BitVec 128) :
    evalBinOp .bitOr (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.scalar ⟨.i64, false, Spec.u64Or (truncateBits .i64 x) (truncateBits .i64 y)⟩) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq, Spec.u64Or]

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

private theorem evalBinOp_u64_eq (x y : BitVec 128) :
    evalBinOp .eq (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.bool (decodeScalar ⟨.i64, false, x⟩ == decodeScalar ⟨.i64, false, y⟩)) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq]

private theorem evalBinOp_u64_lt (x y : BitVec 128) :
    evalBinOp .lt (.scalar ⟨.i64, false, x⟩) (.scalar ⟨.i64, false, y⟩) =
      .ok (.bool (decide (decodeScalar ⟨.i64, false, x⟩ < decodeScalar ⟨.i64, false, y⟩))) := by
  simp [evalBinOp, BinOp.isShift, IntWidth.beq]

private theorem prove_bitsetUnion : Spec.bitsetUnionSpec Captured.program := by
  intro a b ha hb
  refine sym_u64_2_ok
    (name := "bitset_union") (defId := 0) (body := Captured.body_0)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_0 16 (symEntry Captured.body_0 symArgs2) = .ret _)
    a b ha hb ?_
  unfold Spec.isU64 at ha hb
  simp [SymVal.eval, SymScalar.eval, evalBinOpComp_eq, evalBinOp_u64_bitOr,
        truncateBitsComp_eq, env2, Spec.u64Val, ha, hb]

private theorem prove_bitsetIntersect : Spec.bitsetIntersectSpec Captured.program := by
  intro a b ha hb
  refine sym_u64_2_ok
    (name := "bitset_intersect") (defId := 1) (body := Captured.body_1)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_1 16 (symEntry Captured.body_1 symArgs2) = .ret _)
    a b ha hb ?_
  unfold Spec.isU64 at ha hb
  simp [SymVal.eval, SymScalar.eval, evalBinOpComp_eq, evalBinOp_u64_bitAnd,
        truncateBitsComp_eq, env2, Spec.u64Val, ha, hb]

private theorem prove_bitsetDiff : Spec.bitsetDiffSpec Captured.program := by
  intro a b ha hb
  refine sym_u64_2_ok
    (name := "bitset_diff") (defId := 2) (body := Captured.body_2)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_2 16 (symEntry Captured.body_2 symArgs2) = .ret _)
    a b ha hb ?_
  unfold Spec.isU64 at ha hb
  simp [SymVal.eval, SymScalar.eval, evalUnOpComp_eq, evalBinOpComp_eq,
        evalUnOp_u64_not, evalBinOp_u64_bitAnd, truncateBitsComp_eq, trunc_u64Not,
        env2, Spec.u64Val, ha, hb]

private theorem prove_bitsetSubset : Spec.bitsetSubsetSpec Captured.program := by
  intro a b ha hb
  refine sym_u64_2_ok
    (name := "bitset_subset") (defId := 3) (body := Captured.body_3)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_3 16 (symEntry Captured.body_3 symArgs2) = .ret _)
    a b ha hb ?_
  unfold Spec.isU64 at ha hb
  simp [SymVal.eval, SymBool.eval, SymScalar.eval, evalUnOpComp_eq, evalBinOpComp_eq,
        evalUnOp_u64_not, evalBinOp_u64_bitAnd, evalBinOp_u64_eq,
        truncateBitsComp_eq, trunc_u64Not, trunc64_0, env2, Spec.u64Val, ha, hb]

private theorem prove_framePreserved : Spec.framePreservedSpec Captured.program := by
  intro pre post mask hPre hPost hMask
  refine sym_u64_3_ok
    (name := "frame_preserved") (defId := 4) (body := Captured.body_4)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_4 32 (symEntry Captured.body_4 symArgs3) = .ret _)
    pre post mask hPre hPost hMask ?_
  unfold Spec.isU64 at hPre hPost hMask
  simp [SymVal.eval, SymBool.eval, SymScalar.eval, evalUnOpComp_eq, evalBinOpComp_eq,
        evalUnOp_u64_not, evalBinOp_u64_bitXor, evalBinOp_u64_bitAnd, evalBinOp_u64_eq,
        truncateBitsComp_eq, trunc_u64Xor, trunc_u64Not, trunc64_0,
        env3, Spec.u64Val, hPre, hPost, hMask]

private theorem prove_applyMaskedUpdate : Spec.applyMaskedUpdateSpec Captured.program := by
  intro pre next mask hPre hNext hMask
  refine sym_u64_3_ok
    (name := "apply_masked_update") (defId := 5) (body := Captured.body_5)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_5 32 (symEntry Captured.body_5 symArgs3) = .ret _)
    pre next mask hPre hNext hMask ?_
  unfold Spec.isU64 at hPre hNext hMask
  simp [SymVal.eval, SymScalar.eval, evalUnOpComp_eq, evalBinOpComp_eq,
        evalUnOp_u64_not, evalBinOp_u64_bitAnd, evalBinOp_u64_bitOr,
        truncateBitsComp_eq, trunc_u64Not, trunc_u64And, env3, Spec.u64Val, hPre, hNext, hMask]

private theorem prove_detourDepth : Spec.detourDepthSpec Captured.program := by
  intro s hs
  refine sym_u64_1_ok
    (name := "detour_depth") (defId := 6) (body := Captured.body_6)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_6 16 (symEntry Captured.body_6 symArgs1) = .ret _)
    s hs ?_
  unfold Spec.isU64 at hs
  simp [SymVal.eval, SymScalar.eval, evalBinOpComp_eq, evalBinOp_u64_bitAnd,
        truncateBitsComp_eq, trunc64_15, env1, Spec.u64Val, hs]

private theorem prove_detourCanPush : Spec.detourCanPushSpec Captured.program := by
  intro s hs
  refine sym_u64_1_ok
    (name := "detour_can_push") (defId := 7) (body := Captured.body_7)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_7 16 (symEntry Captured.body_7 symArgs1) = .ret _)
    s hs ?_
  unfold Spec.isU64 at hs
  simp [SymVal.eval, SymBool.eval, SymScalar.eval, evalBinOpComp_eq,
        evalBinOp_u64_bitAnd, evalBinOp_u64_lt,
        truncateBitsComp_eq, trunc64_4, trunc64_15, env1, Spec.u64Val, hs]

private theorem prove_navFrontierStep : Spec.navFrontierStepSpec Captured.program := by
  intro v n hv hn
  refine sym_u64_2_ok
    (name := "nav_frontier_step") (defId := 8) (body := Captured.body_8)
    rfl rfl rfl rfl rfl (rfl : symRunSteps Captured.body_8 16 (symEntry Captured.body_8 symArgs2) = .ret _)
    v n hv hn ?_
  unfold Spec.isU64 at hv hn
  simp [SymVal.eval, SymScalar.eval, evalBinOpComp_eq, evalBinOp_u64_bitOr,
        truncateBitsComp_eq, env2, Spec.u64Val, hv, hn]

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, verified_all_bodies, ?_⟩
  exact ⟨prove_framePreserved, prove_applyMaskedUpdate, prove_bitsetUnion,
         prove_bitsetIntersect, prove_bitsetDiff, prove_bitsetSubset,
         prove_detourDepth, prove_detourCanPush, prove_navFrontierStep⟩

end Proof
