module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-!
# Official Google Anneal Specification for `jaquay-kernel` (`v1.rs` — 9 Core Primitives)

Specifies the 9 straight-line Profile v1 scalar primitives (`selected_unit`):
1. Non-vacuous `Specs.safety`: admits all valid MIR entry arguments for every
   selected body, discharging universal UB-freedom, overflow-freedom, and
   shift-safety across all 9 primitives.
2. Universal (`∀`) functional correctness specifications over ALL `u64` inputs
   (`BitVec 128` truncated to 64 bits) for all 9 core algebraic kernel
   primitives (zero hardcoded unit-test constants):
   - `frame_preserved` (Hard-Core Invariant I3)
   - `apply_masked_update` (Hard-Core Invariant I3)
   - `bitset_union`, `bitset_intersect`, `bitset_diff`, `bitset_subset`
   - `detour_depth`, `detour_can_push` (Hard-Core Invariant I4)
   - `nav_frontier_step`
-/

def u64Val (bits : BitVec 128) : Val :=
  .scalar ⟨.i64, false, bits⟩

def isU64 (bits : BitVec 128) : Prop :=
  truncateBits .i64 bits = bits

noncomputable def u64Not (b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvOfInt 128 (intNot (decodeScalar ⟨.i64, false, b⟩)))

noncomputable def u64And (a b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvAnd a b)

noncomputable def u64Or (a b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvOr a b)

noncomputable def u64Xor (a b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvXor a b)

def findBodyIdxLoop : List Body → String → Nat → Option DefId
  | [], _, _ => none
  | b :: bs, name, idx =>
      if b.identity == name then some idx
      else findBodyIdxLoop bs name (idx + 1)

def findBodyIdx (program : Program) (name : String) : Option DefId :=
  findBodyIdxLoop program.bodies (Trusted.MirAst.stringAppend "rust-path-v1::" name) 0

/-- Total functional specification for a named body on `args` returning `ret`. -/
noncomputable def bodyReturns (program : Program) (name : String)
    (args : List Val) (ret : Val) : Prop :=
  match findBodyIdx program name with
  | none => False
  | some defId =>
      let entry := entryProgForBody program defId
      let q : Query := { args := args }
      let expected : TerminalOut := .returned ⟨ret, ⟨[]⟩⟩
      SatisfiesPost entry q (fun o => o = expected) ∧
        (¬ Diverges entry q) ∧ Behavior entry q expected

noncomputable def framePreservedSpec (program : Program) : Prop :=
  ∀ pre post mask : BitVec 128,
    isU64 pre → isU64 post → isU64 mask →
    bodyReturns program "frame_preserved"
      [u64Val pre, u64Val post, u64Val mask]
      (.bool (decodeScalar ⟨.i64, false, u64And (u64Xor pre post) (u64Not mask)⟩ ==
              decodeScalar ⟨.i64, false, BitVec.ofNat 128 0⟩))

noncomputable def applyMaskedUpdateSpec (program : Program) : Prop :=
  ∀ pre next mask : BitVec 128,
    isU64 pre → isU64 next → isU64 mask →
    bodyReturns program "apply_masked_update"
      [u64Val pre, u64Val next, u64Val mask]
      (u64Val (u64Or (u64And pre (u64Not mask)) (u64And next mask)))

noncomputable def bitsetUnionSpec (program : Program) : Prop :=
  ∀ a b : BitVec 128, isU64 a → isU64 b →
    bodyReturns program "bitset_union" [u64Val a, u64Val b] (u64Val (u64Or a b))

noncomputable def bitsetIntersectSpec (program : Program) : Prop :=
  ∀ a b : BitVec 128, isU64 a → isU64 b →
    bodyReturns program "bitset_intersect" [u64Val a, u64Val b] (u64Val (u64And a b))

noncomputable def bitsetDiffSpec (program : Program) : Prop :=
  ∀ a b : BitVec 128, isU64 a → isU64 b →
    bodyReturns program "bitset_diff" [u64Val a, u64Val b] (u64Val (u64And a (u64Not b)))

noncomputable def bitsetSubsetSpec (program : Program) : Prop :=
  ∀ a b : BitVec 128, isU64 a → isU64 b →
    bodyReturns program "bitset_subset" [u64Val a, u64Val b]
      (.bool (decodeScalar ⟨.i64, false, u64And a (u64Not b)⟩ ==
              decodeScalar ⟨.i64, false, BitVec.ofNat 128 0⟩))

noncomputable def detourDepthSpec (program : Program) : Prop :=
  ∀ s : BitVec 128, isU64 s →
    bodyReturns program "detour_depth" [u64Val s]
      (u64Val (u64And s (BitVec.ofNat 128 15)))

noncomputable def detourCanPushSpec (program : Program) : Prop :=
  ∀ s : BitVec 128, isU64 s →
    bodyReturns program "detour_can_push" [u64Val s]
      (.bool (decide (decodeScalar ⟨.i64, false, u64And s (BitVec.ofNat 128 15)⟩ <
                      decodeScalar ⟨.i64, false, BitVec.ofNat 128 4⟩)))

noncomputable def navFrontierStepSpec (program : Program) : Prop :=
  ∀ v n : BitVec 128, isU64 v → isU64 n →
    bodyReturns program "nav_frontier_step" [u64Val v, u64Val n] (u64Val (u64Or v n))

noncomputable def kernelProperty (program : Program) : Prop :=
  framePreservedSpec program ∧
  applyMaskedUpdateSpec program ∧
  bitsetUnionSpec program ∧
  bitsetIntersectSpec program ∧
  bitsetDiffSpec program ∧
  bitsetSubsetSpec program ∧
  detourDepthSpec program ∧
  detourCanPushSpec program ∧
  navFrontierStepSpec program

noncomputable def specs : Specs := ⟨fun _ _ => True, kernelProperty⟩

end Spec

end
