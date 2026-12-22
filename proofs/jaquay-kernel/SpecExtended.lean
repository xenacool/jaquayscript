module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-!
# Official Google Anneal Specification for `jaquay-kernel` (`v1.rs` — Extended 20 Primitives)

Specifies the 20 extended Profile v1 scalar primitives (`selected_unit`):
1. Non-vacuous `Specs.safety`: admits all valid MIR entry arguments for all 20
   selected bodies, discharging universal MIR fault-freedom (`BodyVerified`).
2. Universal (`∀`) non-echo functional correctness specifications over ALL inputs
   (zero concrete witness constants):
   - Packed 15-bit return-address codec (`Nat` arithmetic + direct MIR round-trip):
     `ret_addr_valid`, `encode_ret_addr_raw`, `decode_ret_addr_node`, `decode_ret_addr_stmt`,
     `retAddrMirRoundTripSpec`
   - Checked signed 64-bit multiplication & bounded range predicates (unbounded `Int`):
     `checked_mul_safe`, `checked_mul_in_bounds`, `checked_add_in_bounds`, `checked_sub_in_bounds`
   - 4-word `BitSet256` frame preservation & set algebra:
     `bitset256_is_empty`, `bitset256_contains`, `bitset256_subset`,
     `bitset256_intersects`, `bitset256_frame_preserved`
   - Overflow-free `u64`/`u128` exact rational & sound unit-interval verdicts (unbounded `Nat`):
     `rat_u64_in_unit`, `rat_u64_le`, `rat_u64_lt`, `rat_u64_eq`,
     `rat_interval_valid_u64`, `rat_interval_ge_verdict_u64`, `rat_interval_le_verdict_u64`
-/

def u16Val (bits : BitVec 128) : Val :=
  .scalar ⟨.i16, false, bits⟩

def isU16 (bits : BitVec 128) : Prop :=
  truncateBits .i16 bits = bits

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

def i64MinInt : Int := Int.negSucc 9223372036854775807
def i64MaxInt : Int := Int.ofNat 9223372036854775807

noncomputable def u64Not (b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvOfInt 128 (intNot (decodeScalar ⟨.i64, false, b⟩)))

noncomputable def u64And (a b : BitVec 128) : BitVec 128 :=
  truncateBits .i64 (bvAnd a b)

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

/-! ### Group 1: Packed 15-Bit Return-Address Codec -/

noncomputable def retAddrValidSpec (program : Program) : Prop :=
  ∀ node stmt : BitVec 128, isU16 node → isU16 stmt →
    bodyReturns program "ret_addr_valid" [u16Val node, u16Val stmt]
      (.bool (decide (node.toNat < 256) && decide (stmt.toNat < 128)))

noncomputable def encodeRetAddrRawSpec (program : Program) : Prop :=
  ∀ node stmt : BitVec 128, isU16 node → isU16 stmt →
    bodyReturns program "encode_ret_addr_raw" [u16Val node, u16Val stmt]
      (u64Val (BitVec.ofNat 128 ((node.toNat % 256) * 128 + stmt.toNat % 128)))

noncomputable def decodeRetAddrNodeSpec (program : Program) : Prop :=
  ∀ r : BitVec 128, isU64 r →
    bodyReturns program "decode_ret_addr_node" [u64Val r]
      (u16Val (BitVec.ofNat 128 ((r.toNat % 32768) / 128)))

noncomputable def decodeRetAddrStmtSpec (program : Program) : Prop :=
  ∀ r : BitVec 128, isU64 r →
    bodyReturns program "decode_ret_addr_stmt" [u64Val r]
      (u16Val (BitVec.ofNat 128 (r.toNat % 128)))

/-- Direct MIR bijectivity & round-trip composition for the 15-bit return-address codec. -/
noncomputable def retAddrMirRoundTripSpec (program : Program) : Prop :=
  (∀ node stmt : BitVec 128, isU16 node → isU16 stmt →
    node.toNat < 256 → stmt.toNat < 128 →
    ∃ enc : BitVec 128,
      isU64 enc ∧ enc.toNat < 32768 ∧
      bodyReturns program "encode_ret_addr_raw" [u16Val node, u16Val stmt] (u64Val enc) ∧
      bodyReturns program "decode_ret_addr_node" [u64Val enc] (u16Val node) ∧
      bodyReturns program "decode_ret_addr_stmt" [u64Val enc] (u16Val stmt)) ∧
  (∀ r : BitVec 128, isU64 r →
    ∃ n s : BitVec 128,
      isU16 n ∧ isU16 s ∧
      bodyReturns program "decode_ret_addr_node" [u64Val r] (u16Val n) ∧
      bodyReturns program "decode_ret_addr_stmt" [u64Val r] (u16Val s) ∧
      bodyReturns program "encode_ret_addr_raw" [u16Val n, u16Val s]
        (u64Val (BitVec.ofNat 128 (r.toNat % 32768))))

/-! ### Group 2: Checked Signed 64-Bit Multiplication & Bounded Range Predicates -/

noncomputable def checkedMulSafeSpec (program : Program) : Prop :=
  ∀ a b : BitVec 128, isI64 a → isI64 b →
    bodyReturns program "checked_mul_safe" [i64Val a, i64Val b]
      (.bool (decide (i64MinInt ≤ i64Dec a * i64Dec b) &&
              decide (i64Dec a * i64Dec b ≤ i64MaxInt)))

noncomputable def checkedMulInBoundsSpec (program : Program) : Prop :=
  ∀ a b lo hi : BitVec 128,
    isI64 a → isI64 b → isI64 lo → isI64 hi →
    bodyReturns program "checked_mul_in_bounds" [i64Val a, i64Val b, i64Val lo, i64Val hi]
      (.bool (decide (i64Dec lo ≤ i64Dec hi) &&
              decide (i64Dec lo ≤ i64Dec a * i64Dec b) &&
              decide (i64Dec a * i64Dec b ≤ i64Dec hi)))

noncomputable def checkedAddInBoundsSpec (program : Program) : Prop :=
  ∀ a b lo hi : BitVec 128,
    isI64 a → isI64 b → isI64 lo → isI64 hi →
    bodyReturns program "checked_add_in_bounds" [i64Val a, i64Val b, i64Val lo, i64Val hi]
      (.bool (decide (i64Dec lo ≤ i64Dec hi) &&
              decide (i64Dec lo ≤ i64Dec a + i64Dec b) &&
              decide (i64Dec a + i64Dec b ≤ i64Dec hi)))

noncomputable def checkedSubInBoundsSpec (program : Program) : Prop :=
  ∀ a b lo hi : BitVec 128,
    isI64 a → isI64 b → isI64 lo → isI64 hi →
    bodyReturns program "checked_sub_in_bounds" [i64Val a, i64Val b, i64Val lo, i64Val hi]
      (.bool (decide (i64Dec lo ≤ i64Dec hi) &&
              decide (i64Dec lo ≤ i64Dec a - i64Dec b) &&
              decide (i64Dec a - i64Dec b ≤ i64Dec hi)))

/-! ### Group 3: 4-Word `BitSet256` Frame Preservation & Set Algebra -/

noncomputable def bitset256IsEmptySpec (program : Program) : Prop :=
  ∀ w0 w1 w2 w3 : BitVec 128,
    isU64 w0 → isU64 w1 → isU64 w2 → isU64 w3 →
    bodyReturns program "bitset256_is_empty"
      [u64Val w0, u64Val w1, u64Val w2, u64Val w3]
      (.bool (decide (w0.toNat = 0) && decide (w1.toNat = 0) &&
              decide (w2.toNat = 0) && decide (w3.toNat = 0)))

noncomputable def bitset256ContainsSpec (program : Program) : Prop :=
  ∀ w0 w1 w2 w3 idx : BitVec 128,
    isU64 w0 → isU64 w1 → isU64 w2 → isU64 w3 → isU32 idx →
    bodyReturns program "bitset256_contains"
      [u64Val w0, u64Val w1, u64Val w2, u64Val w3, u32Val idx]
      (.bool (if decide (idx.toNat < 64) then Nat.testBit w0.toNat idx.toNat
              else if decide (idx.toNat < 128) then Nat.testBit w1.toNat (idx.toNat - 64)
              else if decide (idx.toNat < 192) then Nat.testBit w2.toNat (idx.toNat - 128)
              else if decide (idx.toNat < 256) then Nat.testBit w3.toNat (idx.toNat - 192)
              else false))

noncomputable def bitset256SubsetSpec (program : Program) : Prop :=
  ∀ a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 128,
    isU64 a0 → isU64 a1 → isU64 a2 → isU64 a3 →
    isU64 b0 → isU64 b1 → isU64 b2 → isU64 b3 →
    bodyReturns program "bitset256_subset"
      [u64Val a0, u64Val a1, u64Val a2, u64Val a3,
       u64Val b0, u64Val b1, u64Val b2, u64Val b3]
      (.bool (decide ((u64And a0 (u64Not b0)).toNat = 0) &&
              decide ((u64And a1 (u64Not b1)).toNat = 0) &&
              decide ((u64And a2 (u64Not b2)).toNat = 0) &&
              decide ((u64And a3 (u64Not b3)).toNat = 0)))

noncomputable def bitset256IntersectsSpec (program : Program) : Prop :=
  ∀ a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 128,
    isU64 a0 → isU64 a1 → isU64 a2 → isU64 a3 →
    isU64 b0 → isU64 b1 → isU64 b2 → isU64 b3 →
    bodyReturns program "bitset256_intersects"
      [u64Val a0, u64Val a1, u64Val a2, u64Val a3,
       u64Val b0, u64Val b1, u64Val b2, u64Val b3]
      (.bool (decide ((u64And a0 b0).toNat ≠ 0) ||
              decide ((u64And a1 b1).toNat ≠ 0) ||
              decide ((u64And a2 b2).toNat ≠ 0) ||
              decide ((u64And a3 b3).toNat ≠ 0)))

noncomputable def bitset256FramePreservedSpec (program : Program) : Prop :=
  ∀ p0 p1 p2 p3 q0 q1 q2 q3 m0 m1 m2 m3 : BitVec 128,
    isU64 p0 → isU64 p1 → isU64 p2 → isU64 p3 →
    isU64 q0 → isU64 q1 → isU64 q2 → isU64 q3 →
    isU64 m0 → isU64 m1 → isU64 m2 → isU64 m3 →
    bodyReturns program "bitset256_frame_preserved"
      [u64Val p0, u64Val p1, u64Val p2, u64Val p3,
       u64Val q0, u64Val q1, u64Val q2, u64Val q3,
       u64Val m0, u64Val m1, u64Val m2, u64Val m3]
      (.bool (decide ((u64And (u64Xor p0 q0) (u64Not m0)).toNat = 0) &&
              decide ((u64And (u64Xor p1 q1) (u64Not m1)).toNat = 0) &&
              decide ((u64And (u64Xor p2 q2) (u64Not m2)).toNat = 0) &&
              decide ((u64And (u64Xor p3 q3) (u64Not m3)).toNat = 0)))

/-! ### Group 4: Exact Overflow-Free `u64` Rational & Unit-Interval Verdicts -/

noncomputable def ratU64InUnitSpec (program : Program) : Prop :=
  ∀ num den : BitVec 128, isU64 num → isU64 den →
    bodyReturns program "rat_u64_in_unit" [u64Val num, u64Val den]
      (.bool (decide (den.toNat ≠ 0) && decide (num.toNat ≤ den.toNat)))

noncomputable def ratU64LeSpec (program : Program) : Prop :=
  ∀ n1 d1 n2 d2 : BitVec 128,
    isU64 n1 → isU64 d1 → isU64 n2 → isU64 d2 →
    bodyReturns program "rat_u64_le" [u64Val n1, u64Val d1, u64Val n2, u64Val d2]
      (.bool (decide (d1.toNat ≠ 0) && decide (d2.toNat ≠ 0) &&
              decide (n1.toNat * d2.toNat ≤ n2.toNat * d1.toNat)))

noncomputable def ratU64LtSpec (program : Program) : Prop :=
  ∀ n1 d1 n2 d2 : BitVec 128,
    isU64 n1 → isU64 d1 → isU64 n2 → isU64 d2 →
    bodyReturns program "rat_u64_lt" [u64Val n1, u64Val d1, u64Val n2, u64Val d2]
      (.bool (decide (d1.toNat ≠ 0) && decide (d2.toNat ≠ 0) &&
              decide (n1.toNat * d2.toNat < n2.toNat * d1.toNat)))

noncomputable def ratU64EqSpec (program : Program) : Prop :=
  ∀ n1 d1 n2 d2 : BitVec 128,
    isU64 n1 → isU64 d1 → isU64 n2 → isU64 d2 →
    bodyReturns program "rat_u64_eq" [u64Val n1, u64Val d1, u64Val n2, u64Val d2]
      (.bool (decide (d1.toNat ≠ 0) && decide (d2.toNat ≠ 0) &&
              decide (n1.toNat * d2.toNat = n2.toNat * d1.toNat)))

noncomputable def ratIntervalValidU64Spec (program : Program) : Prop :=
  ∀ loN loD hiN hiD : BitVec 128,
    isU64 loN → isU64 loD → isU64 hiN → isU64 hiD →
    bodyReturns program "rat_interval_valid_u64"
      [u64Val loN, u64Val loD, u64Val hiN, u64Val hiD]
      (.bool (decide (loD.toNat ≠ 0) && decide (hiD.toNat ≠ 0) &&
              decide (loN.toNat ≤ loD.toNat) && decide (hiN.toNat ≤ hiD.toNat) &&
              decide (loN.toNat * hiD.toNat ≤ hiN.toNat * loD.toNat)))

def ratIntervalGeVerdictMath (loN loD hiN hiD tN tD : Nat) : Nat :=
  if decide (loD = 0 ∨ hiD = 0 ∨ tD = 0) then 0
  else if decide (loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) then 0
  else if decide (tN * loD ≤ loN * tD) then 1
  else if decide (hiN * tD < tN * hiD) then 2
  else 3

def ratIntervalLeVerdictMath (loN loD hiN hiD tN tD : Nat) : Nat :=
  if decide (loD = 0 ∨ hiD = 0 ∨ tD = 0) then 0
  else if decide (loD < loN ∨ hiD < hiN ∨ hiN * loD < loN * hiD) then 0
  else if decide (hiN * tD ≤ tN * hiD) then 1
  else if decide (tN * loD < loN * tD) then 2
  else 3

noncomputable def ratIntervalGeVerdictU64Spec (program : Program) : Prop :=
  ∀ loN loD hiN hiD tN tD : BitVec 128,
    isU64 loN → isU64 loD → isU64 hiN → isU64 hiD → isU64 tN → isU64 tD →
    bodyReturns program "rat_interval_ge_verdict_u64"
      [u64Val loN, u64Val loD, u64Val hiN, u64Val hiD, u64Val tN, u64Val tD]
      (u32Val (BitVec.ofNat 128
        (ratIntervalGeVerdictMath loN.toNat loD.toNat hiN.toNat hiD.toNat tN.toNat tD.toNat)))

noncomputable def ratIntervalLeVerdictU64Spec (program : Program) : Prop :=
  ∀ loN loD hiN hiD tN tD : BitVec 128,
    isU64 loN → isU64 loD → isU64 hiN → isU64 hiD → isU64 tN → isU64 tD →
    bodyReturns program "rat_interval_le_verdict_u64"
      [u64Val loN, u64Val loD, u64Val hiN, u64Val hiD, u64Val tN, u64Val tD]
      (u32Val (BitVec.ofNat 128
        (ratIntervalLeVerdictMath loN.toNat loD.toNat hiN.toNat hiD.toNat tN.toNat tD.toNat)))

noncomputable def extendedProperty (program : Program) : Prop :=
  retAddrValidSpec program ∧
  encodeRetAddrRawSpec program ∧
  decodeRetAddrNodeSpec program ∧
  decodeRetAddrStmtSpec program ∧
  retAddrMirRoundTripSpec program ∧
  checkedMulSafeSpec program ∧
  checkedMulInBoundsSpec program ∧
  checkedAddInBoundsSpec program ∧
  checkedSubInBoundsSpec program ∧
  bitset256IsEmptySpec program ∧
  bitset256ContainsSpec program ∧
  bitset256SubsetSpec program ∧
  bitset256IntersectsSpec program ∧
  bitset256FramePreservedSpec program ∧
  ratU64InUnitSpec program ∧
  ratU64LeSpec program ∧
  ratU64LtSpec program ∧
  ratU64EqSpec program ∧
  ratIntervalValidU64Spec program ∧
  ratIntervalGeVerdictU64Spec program ∧
  ratIntervalLeVerdictU64Spec program

noncomputable def specs : Specs := ⟨fun _ _ => True, extendedProperty⟩

end Spec

end
