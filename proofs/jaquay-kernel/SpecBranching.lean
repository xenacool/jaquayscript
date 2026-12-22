module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-!
# Official Google Anneal Specification for `jaquay-kernel` (`v1.rs` — All 15 Branching Functions)

Specifies all 15 branching callable Profile v1 scalar functions (`selected_unit`):
1. Non-vacuous `Specs.safety`: admits all valid MIR entry arguments for all 15
   branching functions, discharging universal MIR fault-freedom (`BodyVerified`).
2. Universal (`∀`) functional correctness specifications over ALL inputs (zero
   concrete witness constants) for ALL 15 branching functions:
   - Total 64-bit BitSet & NavMap shift guards:
     `bitset_bit`, `bitset_contains`, `bitset_insert`, `bitset_remove`, `nav_can_step`
   - Signed 64-bit bounds & non-echo unbounded-`Int` arithmetic specs:
     `in_bounds`, `clamp_i64`, `checked_add_safe`, `checked_sub_safe`,
     `checked_div_safe`, `sat_add_bounded`, `sat_sub_bounded`
   - Packed 4-slot detour stack + direct MIR push/top/pop round-trip:
     `detour_push_packed`, `detour_top_packed`, `detour_pop_packed`, `detourMirRoundTrip`
-/

def u32Val (bits : BitVec 128) : Val :=
  .scalar ⟨.i32, false, bits⟩

def isU32 (bits : BitVec 128) : Prop :=
  truncateBits .i32 bits = bits

def u64Val (bits : BitVec 128) : Val :=
  .scalar ⟨.i64, false, bits⟩

def isU64 (bits : BitVec 128) : Prop :=
  truncateBits .i64 bits = bits

def i64Val (bits : BitVec 128) : Val :=
  .scalar ⟨.i64, true, bits⟩

def isI64 (bits : BitVec 128) : Prop :=
  truncateBits .i64 bits = bits

noncomputable def i64Dec (bits : BitVec 128) : Int :=
  decodeScalar ⟨.i64, true, bits⟩

noncomputable def i64OfInt (x : Int) : BitVec 128 :=
  truncateBits .i64 (bvOfInt 128 x)

def i64MinInt : Int := Int.negSucc 9223372036854775807
def i64MaxInt : Int := Int.ofNat 9223372036854775807

def clampMath (x lo hi : Int) : Int :=
  if decide (hi < lo) then lo
  else if decide (x < lo) then lo
  else if decide (hi < x) then hi
  else x

noncomputable def u64Not (b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvOfInt 128 (intNot (decodeScalar ⟨.i64, false, b⟩)))

noncomputable def u64And (a b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvAnd a b)

noncomputable def u64Or (a b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvOr a b)

noncomputable def u64ShlNat (x : BitVec 128) (n : Nat) : BitVec 128 :=
  truncateBits .i64 (bvOfInt 128 (intShiftLeft (Int.ofNat x.toNat) n))

noncomputable def u64ShrNat (x : BitVec 128) (n : Nat) : BitVec 128 :=
  truncateBits .i64 (bvOfInt 128 (intShiftRight (Int.ofNat x.toNat) n))

def retAddrMask : BitVec 128 := BitVec.ofNat 128 32767
def depthMask : BitVec 128 := BitVec.ofNat 128 15

noncomputable def detourPushMath (stack retAddr : BitVec 128) : BitVec 128 :=
  let depth := (u64And stack depthMask).toNat
  let payload := u64And retAddr retAddrMask
  if depth == 0 then
    u64Or (u64Or (u64And (u64And stack (u64Not (u64ShlNat retAddrMask 4))) (u64Not depthMask))
      (u64ShlNat payload 4)) (BitVec.ofNat 128 1)
  else if depth == 1 then
    u64Or (u64Or (u64And (u64And stack (u64Not (u64ShlNat retAddrMask 19))) (u64Not depthMask))
      (u64ShlNat payload 19)) (BitVec.ofNat 128 2)
  else if depth == 2 then
    u64Or (u64Or (u64And (u64And stack (u64Not (u64ShlNat retAddrMask 34))) (u64Not depthMask))
      (u64ShlNat payload 34)) (BitVec.ofNat 128 3)
  else if depth == 3 then
    u64Or (u64Or (u64And (u64And stack (u64Not (u64ShlNat retAddrMask 49))) (u64Not depthMask))
      (u64ShlNat payload 49)) (BitVec.ofNat 128 4)
  else
    stack

noncomputable def detourTopMath (stack : BitVec 128) : BitVec 128 :=
  let depth := (u64And stack depthMask).toNat
  if depth == 1 then u64And (u64ShrNat stack 4) retAddrMask
  else if depth == 2 then u64And (u64ShrNat stack 19) retAddrMask
  else if depth == 3 then u64And (u64ShrNat stack 34) retAddrMask
  else if depth == 4 then u64And (u64ShrNat stack 49) retAddrMask
  else BitVec.ofNat 128 0

noncomputable def detourPopMath (stack : BitVec 128) : BitVec 128 :=
  let depth := (u64And stack depthMask).toNat
  if depth == 1 then
    u64Or (u64And (u64And stack (u64Not (u64ShlNat retAddrMask 4))) (u64Not depthMask))
      (BitVec.ofNat 128 0)
  else if depth == 2 then
    u64Or (u64And (u64And stack (u64Not (u64ShlNat retAddrMask 19))) (u64Not depthMask))
      (BitVec.ofNat 128 1)
  else if depth == 3 then
    u64Or (u64And (u64And stack (u64Not (u64ShlNat retAddrMask 34))) (u64Not depthMask))
      (BitVec.ofNat 128 2)
  else if depth == 4 then
    u64Or (u64And (u64And stack (u64Not (u64ShlNat retAddrMask 49))) (u64Not depthMask))
      (BitVec.ofNat 128 3)
  else
    stack

/-- A packed detour stack is canonical at its next push slot when `depth < 4`
    and the slot at `depth` is currently zeroed. -/
noncomputable def detourSlotClear (stack : BitVec 128) : Prop :=
  let depth := (u64And stack depthMask).toNat
  (depth = 0 ∧ u64And stack (u64ShlNat retAddrMask 4) = BitVec.ofNat 128 0) ∨
  (depth = 1 ∧ u64And stack (u64ShlNat retAddrMask 19) = BitVec.ofNat 128 0) ∨
  (depth = 2 ∧ u64And stack (u64ShlNat retAddrMask 34) = BitVec.ofNat 128 0) ∨
  (depth = 3 ∧ u64And stack (u64ShlNat retAddrMask 49) = BitVec.ofNat 128 0)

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

/-! ### Group 1: Total 64-Bit BitSet & NavMap Shift Guards -/

noncomputable def bitsetBitSpec (program : Program) : Prop :=
  ∀ idx : BitVec 128, isU32 idx →
    bodyReturns program "bitset_bit" [u32Val idx]
      (if decide (idx.toNat < 64) then u64Val (u64ShlNat (BitVec.ofNat 128 1) idx.toNat)
       else u64Val (BitVec.ofNat 128 0))

noncomputable def bitsetContainsSpec (program : Program) : Prop :=
  ∀ set idx : BitVec 128, isU64 set → isU32 idx →
    bodyReturns program "bitset_contains" [u64Val set, u32Val idx]
      (if decide (idx.toNat < 64) then
         .bool (decodeScalar ⟨.i64, false, u64And (u64ShrNat set idx.toNat) (BitVec.ofNat 128 1)⟩ !=
                decodeScalar ⟨.i64, false, BitVec.ofNat 128 0⟩)
       else .bool false)

noncomputable def bitsetInsertSpec (program : Program) : Prop :=
  ∀ set idx : BitVec 128, isU64 set → isU32 idx →
    bodyReturns program "bitset_insert" [u64Val set, u32Val idx]
      (if decide (idx.toNat < 64) then
         u64Val (u64Or set (u64ShlNat (BitVec.ofNat 128 1) idx.toNat))
       else u64Val set)

noncomputable def bitsetRemoveSpec (program : Program) : Prop :=
  ∀ set idx : BitVec 128, isU64 set → isU32 idx →
    bodyReturns program "bitset_remove" [u64Val set, u32Val idx]
      (if decide (idx.toNat < 64) then
         u64Val (u64And set (u64Not (u64ShlNat (BitVec.ofNat 128 1) idx.toNat)))
       else u64Val set)

noncomputable def navCanStepSpec (program : Program) : Prop :=
  ∀ fromR toR mask : BitVec 128, isU32 fromR → isU32 toR → isU64 mask →
    bodyReturns program "nav_can_step" [u32Val fromR, u32Val toR, u64Val mask]
      (if decide (fromR.toNat < 64) && decide (toR.toNat < 64) then
         .bool (decodeScalar ⟨.i64, false, u64And (u64ShrNat mask toR.toNat) (BitVec.ofNat 128 1)⟩ !=
                decodeScalar ⟨.i64, false, BitVec.ofNat 128 0⟩)
       else .bool false)

/-! ### Group 2: Signed 64-Bit Bounds & Non-Echo Unbounded-`Int` Arithmetic -/

noncomputable def inBoundsSpec (program : Program) : Prop :=
  ∀ val lo hi : BitVec 128,
    isI64 val → isI64 lo → isI64 hi →
    bodyReturns program "in_bounds"
      [i64Val val, i64Val lo, i64Val hi]
      (.bool (decide (i64Dec lo ≤ i64Dec val) && decide (i64Dec val ≤ i64Dec hi)))

noncomputable def clampI64Spec (program : Program) : Prop :=
  ∀ val lo hi : BitVec 128,
    isI64 val → isI64 lo → isI64 hi →
    bodyReturns program "clamp_i64"
      [i64Val val, i64Val lo, i64Val hi]
      (if decide (i64Dec hi < i64Dec lo) then i64Val lo
       else if decide (i64Dec val < i64Dec lo) then i64Val lo
       else if decide (i64Dec hi < i64Dec val) then i64Val hi
       else i64Val val)

noncomputable def checkedAddSafeSpec (program : Program) : Prop :=
  ∀ a b : BitVec 128, isI64 a → isI64 b →
    bodyReturns program "checked_add_safe" [i64Val a, i64Val b]
      (.bool (decide (i64MinInt ≤ i64Dec a + i64Dec b) &&
              decide (i64Dec a + i64Dec b ≤ i64MaxInt)))

noncomputable def checkedSubSafeSpec (program : Program) : Prop :=
  ∀ a b : BitVec 128, isI64 a → isI64 b →
    bodyReturns program "checked_sub_safe" [i64Val a, i64Val b]
      (.bool (decide (i64MinInt ≤ i64Dec a - i64Dec b) &&
              decide (i64Dec a - i64Dec b ≤ i64MaxInt)))

noncomputable def checkedDivSafeSpec (program : Program) : Prop :=
  ∀ a b : BitVec 128,
    isI64 a → isI64 b →
    bodyReturns program "checked_div_safe"
      [i64Val a, i64Val b]
      (.bool ((i64Dec b != 0) &&
              !((i64Dec a == i64MinInt) &&
                (i64Dec b == Int.negSucc 0))))

noncomputable def satAddBoundedSpec (program : Program) : Prop :=
  ∀ a b lo hi : BitVec 128,
    isI64 a → isI64 b → isI64 lo → isI64 hi →
    bodyReturns program "sat_add_bounded"
      [i64Val a, i64Val b, i64Val lo, i64Val hi]
      (i64Val (i64OfInt (clampMath (i64Dec a + i64Dec b) (i64Dec lo) (i64Dec hi))))

noncomputable def satSubBoundedSpec (program : Program) : Prop :=
  ∀ a b lo hi : BitVec 128,
    isI64 a → isI64 b → isI64 lo → isI64 hi →
    bodyReturns program "sat_sub_bounded"
      [i64Val a, i64Val b, i64Val lo, i64Val hi]
      (i64Val (i64OfInt (clampMath (i64Dec a - i64Dec b) (i64Dec lo) (i64Dec hi))))

/-! ### Group 3: Packed 4-Slot Detour Stack & Direct MIR Round-Trip -/

noncomputable def detourPushPackedSpec (program : Program) : Prop :=
  ∀ stack retAddr : BitVec 128, isU64 stack → isU64 retAddr →
    bodyReturns program "detour_push_packed" [u64Val stack, u64Val retAddr]
      (u64Val (detourPushMath stack retAddr))

noncomputable def detourTopPackedSpec (program : Program) : Prop :=
  ∀ stack : BitVec 128, isU64 stack →
    bodyReturns program "detour_top_packed" [u64Val stack]
      (u64Val (detourTopMath stack))

noncomputable def detourPopPackedSpec (program : Program) : Prop :=
  ∀ stack : BitVec 128, isU64 stack →
    bodyReturns program "detour_pop_packed" [u64Val stack]
      (u64Val (detourPopMath stack))

noncomputable def detourMirRoundTripSpec (program : Program) : Prop :=
  ∀ stack retAddr : BitVec 128, isU64 stack → isU64 retAddr →
    detourSlotClear stack →
    ∃ pushed : BitVec 128,
      isU64 pushed ∧
      bodyReturns program "detour_push_packed" [u64Val stack, u64Val retAddr] (u64Val pushed) ∧
      bodyReturns program "detour_top_packed" [u64Val pushed] (u64Val (u64And retAddr retAddrMask)) ∧
      bodyReturns program "detour_pop_packed" [u64Val pushed] (u64Val stack)

noncomputable def branchingProperty (program : Program) : Prop :=
  bitsetBitSpec program ∧
  bitsetContainsSpec program ∧
  bitsetInsertSpec program ∧
  bitsetRemoveSpec program ∧
  inBoundsSpec program ∧
  clampI64Spec program ∧
  checkedAddSafeSpec program ∧
  checkedSubSafeSpec program ∧
  checkedDivSafeSpec program ∧
  satAddBoundedSpec program ∧
  satSubBoundedSpec program ∧
  detourPushPackedSpec program ∧
  detourTopPackedSpec program ∧
  detourPopPackedSpec program ∧
  navCanStepSpec program ∧
  detourMirRoundTripSpec program

noncomputable def specs : Specs := ⟨fun _ _ => True, branchingProperty⟩

end Spec

end
