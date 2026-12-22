import Lean.Data.Json
import JaquayMetatheory.Kernel
import JaquayMetatheory.Oracle
import JaquayMetatheory.Cert

open Lean (Json ToJson toJson)
open JaquayMetatheory.Temporal
open JaquayMetatheory.Kernel
open JaquayMetatheory.Oracle
open JaquayMetatheory.Cert

namespace JaquayOracleCli

/-! ## Bounds-Safe & Panic-Free Containers and JSON Helpers -/

abbrev SizedArray (α : Type) (n : Nat) := { a : Array α // a.size = n }

def SizedArray.get {α : Type} {n : Nat} (v : SizedArray α n) (i : Fin n) : α :=
  v.1[i.1]'(by rw [v.2]; exact i.2)

def SizedArray.set {α : Type} {n : Nat} (v : SizedArray α n) (i : Fin n) (x : α) : SizedArray α n :=
  ⟨v.1.set i.1 x (by rw [v.2]; exact i.2), by simp [v.2]⟩

def SizedArray.replicate {α : Type} (n : Nat) (x : α) : SizedArray α n :=
  ⟨Array.replicate n x, Array.size_replicate⟩

def mkSizedArray {α : Type} (a : Array α) (n : Nat) (ctx : String) : Except String (SizedArray α n) :=
  if h : a.size = n then
    .ok ⟨a, h⟩
  else
    .error s!"{ctx}: expected length {n}, got {a.size}"

def finPairIdx {n : Nat} (u v : Fin n) : Fin (n * n) :=
  ⟨u.1 * n + v.1, by
    have h1 : (u.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.2
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

def getAt {α : Type} (a : Array α) (i : Nat) (ctx : String) : Except String α :=
  if h : i < a.size then
    .ok a[i]
  else
    .error s!"{ctx}: index {i} out of bounds for length {a.size}"

def setAt {α : Type} (a : Array α) (i : Nat) (x : α) (ctx : String) : Except String (Array α) :=
  if h : i < a.size then
    .ok (a.set i x h)
  else
    .error s!"{ctx}: index {i} out of bounds for length {a.size}"

def getField (j : Json) (k : String) : Except String Json :=
  j.getObjVal? k

def getNat (j : Json) (k : String) : Except String Nat := do
  let v ← getField j k
  v.getNat?

def getInt (j : Json) (k : String) : Except String Int := do
  let v ← getField j k
  v.getInt?

def getStr (j : Json) (k : String) : Except String String := do
  let v ← getField j k
  v.getStr?

def getArr (j : Json) (k : String) : Except String (Array Json) := do
  let v ← getField j k
  v.getArr?

def parseBoolVec (j : Json) (k : String) (n : Nat) : Except String (SizedArray Bool n) := do
  let arr ← getArr j k
  let parsed ← arr.mapM fun x => x.getBool?
  mkSizedArray parsed n s!"field '{k}'"

def mkFin (n : Nat) (idx : Nat) (ctx : String) : Except String (Fin n) :=
  if h : idx < n then
    .ok ⟨idx, h⟩
  else
    .error s!"{ctx}: state index {idx} out of bounds for n={n}"

def parseNatArr (arr : Array Json) (ctx : String) : Except String (Array Nat) :=
  arr.mapM fun x =>
    match x.getNat? with
    | .ok v => .ok v
    | .error e => .error s!"{ctx}: {e}"

def parseIntArrExact (j : Json) (k : String) (len : Nat) : Except String (SizedArray Int len) := do
  let arr ← getArr j k
  let parsed ← arr.mapM fun x => x.getInt?
  mkSizedArray parsed len s!"field '{k}'"

def parseFinTS (j : Json) (nKey initKey edgesKey : String) :
    Except String ((n : Nat) × FinTS n) := do
  let n ← getNat j nKey
  let initArr ← parseBoolVec j initKey n
  let edgeArr ← getArr j edgesKey
  let mut mat : SizedArray Bool (n * n) := SizedArray.replicate (n * n) false
  for e in edgeArr do
    let pair ← e.getArr?
    if pair.size != 2 then
      throw s!"{edgesKey}: edge must have length 2"
    let u ← (← getAt pair 0 edgesKey).getNat?
    let v ← (← getAt pair 1 edgesKey).getNat?
    let fu ← mkFin n u edgesKey
    let fv ← mkFin n v edgesKey
    mat := mat.set (finPairIdx fu fv) true
  let g : FinTS n := {
    init := initArr.get
    step := fun u v => mat.get (finPairIdx u v)
  }
  return ⟨n, g⟩

def parseFinLTS (j : Json) : Except String ((n : Nat) × FinLTS n) := do
  let n ← getNat j "n"
  let initArr ← parseBoolVec j "init" n
  let edgeArr ← getArr j "edges"
  let mut edges : List (Fin n × Nat × Fin n) := []
  for e in edgeArr do
    let triple ← e.getArr?
    if triple.size != 3 then
      throw "edges: labeled edge must be [u, act, v]"
    let u ← (← getAt triple 0 "edges").getNat?
    let a ← (← getAt triple 1 "edges").getNat?
    let v ← (← getAt triple 2 "edges").getNat?
    let fu ← mkFin n u "edges.u"
    let fv ← mkFin n v "edges.v"
    edges := (fu, a, fv) :: edges
  let g : FinLTS n := {
    init := initArr.get
    edges := edges.reverse
  }
  return ⟨n, g⟩

def parseFairness (j : Json) : Except String (List FinFairClause) := do
  let arr ← getArr j "fairness"
  let mut out : List FinFairClause := []
  for item in arr do
    let kstr ← getStr item "kind"
    let kind ← match kstr with
      | "weak" => .ok FairnessKind.weak
      | "strong" => .ok FairnessKind.strong
      | other => .error s!"unknown fairness kind '{other}'"
    let actsArr ← getArr item "acts"
    let acts ← parseNatArr actsArr "fairness.acts"
    out := { kind, acts := acts.toList } :: out
  return out.reverse

def parseSteps (j : Json) (k : String) (n : Nat) : Except String (List (Fin n × Nat)) := do
  let arr ← getArr j k
  let mut out : List (Fin n × Nat) := []
  for item in arr do
    let pair ← item.getArr?
    if pair.size != 2 then
      throw s!"{k}: step must be [state, act]"
    let s ← (← getAt pair 0 k).getNat?
    let a ← (← getAt pair 1 k).getNat?
    let fs ← mkFin n s k
    out := (fs, a) :: out
  return out.reverse

def maxCtlDepth : Nat := 256

def parseCtlFormulaFuel : Nat → (numAtoms : Nat) → Json → Except String (CtlFormula numAtoms)
  | 0, _, _ => .error s!"ctl formula nesting exceeds maximum depth {maxCtlDepth}"
  | fuel + 1, numAtoms, j => do
    let op ← getStr j "op"
    match op with
    | "atom" =>
      let idx ← getNat j "id"
      if h : idx < numAtoms then
        return .atom ⟨idx, h⟩
      else
        throw s!"ctl atom id {idx} out of bounds for numAtoms={numAtoms}"
    | "not" => return .not (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
    | "and" => return .and (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                           (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | "or" => return .or (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                         (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | "implies" => return .implies (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                                   (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | "ex" => return .ex (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
    | "ax" => return .ax (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
    | "ef" => return .ef (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
    | "ag" => return .ag (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
    | "af" => return .af (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
    | "eg" => return .eg (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
    | "eu" => return .eu (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                         (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | "au" => return .au (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                         (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | "ew" => return .ew (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                         (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | "aw" => return .aw (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                         (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | "er" => return .er (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                         (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | "ar" => return .ar (← parseCtlFormulaFuel fuel numAtoms (← getField j "a"))
                         (← parseCtlFormulaFuel fuel numAtoms (← getField j "b"))
    | other => throw s!"unknown CTL op '{other}'"

def parseCtlFormula (numAtoms : Nat) (j : Json) : Except String (CtlFormula numAtoms) :=
  parseCtlFormulaFuel maxCtlDepth numAtoms j

def vecToJson {n : Nat} (f : Fin n → Bool) : Json :=
  let arr : Array Bool := Array.ofFn f
  toJson arr

/-! ## Exact Rational Gaussian Elimination (Result-Checked by `Oracle.checkDtmcCert`) -/

def ratNeg (a : ExactRat) : ExactRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def ratSub (a b : ExactRat) : ExactRat :=
  ExactRat.add a (ratNeg b)

def ratDiv (a b : ExactRat) : Except String ExactRat :=
  if hpos : 0 < b.num then
    let d : Nat := b.num.toNat
    have hd : 0 < d := by omega
    .ok (ExactRat.reduce (a.num * b.den) (a.den * d) (Nat.mul_pos a.den_pos hd))
  else if hneg : b.num < 0 then
    let d : Nat := (-b.num).toNat
    have hd : 0 < d := by omega
    .ok (ExactRat.reduce (-(a.num * b.den)) (a.den * d) (Nat.mul_pos a.den_pos hd))
  else
    .error "division by zero in exact rational solver"

def mkRat (num : Int) (den : Nat) (ctx : String) : Except String ExactRat :=
  if h : 0 < den then
    .ok (ExactRat.reduce num den h)
  else
    .error s!"{ctx}: rational denominator must be > 0"

/-- Solves `A * x = b` over `ExactRat` via Gauss-Jordan elimination (for small `k × k` systems).
    Note: this solver is UNTRUSTED; its output is always verified by the Lean-proved
    `Oracle.checkDtmcCert` before being accepted. -/
def solveLinearRat (mat : Array (Array ExactRat)) (rhs : Array ExactRat) :
    Except String (Array ExactRat) := do
  let k := mat.size
  if rhs.size != k then
    throw s!"linear solver rhs length {rhs.size} != matrix dimension {k}"
  if k == 0 then
    return #[]
  let mut a := mat
  let mut b := rhs
  for col in [0:k] do
    let mut pivOpt : Option Nat := none
    for r in [col:k] do
      let rRow ← getAt a r "solveLinearRat.pivotRow"
      let v ← getAt rRow col "solveLinearRat.pivotVal"
      if !(v.eqv ExactRat.zero) then
        pivOpt := some r
        break
    let some piv := pivOpt | throw s!"singular DTMC linear system at column {col}"
    if piv != col then
      let tmpRow ← getAt a col "solveLinearRat.swapCol"
      let pivRow ← getAt a piv "solveLinearRat.swapPiv"
      a ← setAt a col pivRow "solveLinearRat.swapSetCol"
      a ← setAt a piv tmpRow "solveLinearRat.swapSetPiv"
      let tmpB ← getAt b col "solveLinearRat.swapBCol"
      let pivB ← getAt b piv "solveLinearRat.swapBPiv"
      b ← setAt b col pivB "solveLinearRat.swapBSetCol"
      b ← setAt b piv tmpB "solveLinearRat.swapBSetPiv"
    let colRow ← getAt a col "solveLinearRat.colRow"
    let pval ← getAt colRow col "solveLinearRat.pval"
    let mut row := colRow
    for c in [col:k] do
      let cur ← getAt row c "solveLinearRat.normCell"
      row ← setAt row c (← ratDiv cur pval) "solveLinearRat.normSet"
    a ← setAt a col row "solveLinearRat.normRow"
    let bCol ← getAt b col "solveLinearRat.normB"
    let bColNorm ← ratDiv bCol pval
    b ← setAt b col bColNorm "solveLinearRat.normBSet"
    for r in [0:k] do
      if r != col then
        let rRow0 ← getAt a r "solveLinearRat.elimRow"
        let factor ← getAt rRow0 col "solveLinearRat.elimFactor"
        if !(factor.eqv ExactRat.zero) then
          let mut rrow := rRow0
          for c in [col:k] do
            let rc ← getAt rrow c "solveLinearRat.elimCell"
            let pivC ← getAt row c "solveLinearRat.elimPivCell"
            rrow ← setAt rrow c (ratSub rc (ExactRat.mul factor pivC)) "solveLinearRat.elimSet"
          a ← setAt a r rrow "solveLinearRat.elimRowSet"
          let br ← getAt b r "solveLinearRat.elimB"
          b ← setAt b r (ratSub br (ExactRat.mul factor bColNorm)) "solveLinearRat.elimBSet"
  return b

/-! ## Query Handlers -/

def handleCtl (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinTS j "n" "init" "edges"
  let atomsJson ← getArr j "atoms"
  let numAtoms := atomsJson.size
  let mut atomVecs : Array (BoolVec n) := #[]
  for rowJ in atomsJson do
    let row ← rowJ.getArr?
    let parsed ← row.mapM fun x => x.getBool?
    let sized ← mkSizedArray parsed n "ctl atom row"
    atomVecs := atomVecs.push (BoolVec.ofFn sized.get)
  let atomVecsSized ← mkSizedArray atomVecs numAtoms "ctl atomVecs"
  let formula ← parseCtlFormula numAtoms (← getField j "formula")
  let atomsFn : Fin numAtoms → BoolVec n := atomVecsSized.get
  let sat := evalCtlVec g atomsFn formula
  let reach := evalReachVec g
  let holdsInit := finAll n (fun s => !g.init s || sat.get s)
  return Json.mkObj [
    ("sat", toJson sat.data),
    ("reach", toJson reach.data),
    ("holds_init", toJson holdsInit)
  ]

def handleNoSoftlock (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinTS j "n" "init" "edges"
  let endedArr ← parseBoolVec j "ended" n
  let goalArr ← parseBoolVec j "goal" n
  let holds := evalNoSoftlockFast g endedArr.get goalArr.get
  let reach := evalReachVec g
  let canGoal := evalEFVec g (BoolVec.ofFn goalArr.get)
  return Json.mkObj [
    ("holds", toJson holds),
    ("reach", toJson reach.data),
    ("can_reach_goal", toJson canGoal.data)
  ]

def handleFairLasso (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinLTS j
  let F ← parseFairness j
  let prop ← getStr j "prop"
  let qArr ← parseBoolVec j "q" n
  let stem ← parseSteps j "stem" n
  let cycle ← parseSteps j "cycle" n
  let validLasso := checkFairLasso g F stem cycle
  let validRef ← match prop with
    | "eventually" => .ok (checkFairLassoEventually g F qArr.get stem cycle)
    | "always_eventually" => .ok (checkFairLassoAlwaysEventually g F qArr.get stem cycle)
    | "eventually_always" => .ok (checkFairLassoEventuallyAlways g F qArr.get stem cycle)
    | "leads_to" => do
      let pArr ← parseBoolVec j "p" n
      let pIdx ← getNat j "p_idx"
      .ok (checkFairLassoLeadsTo g F pArr.get qArr.get stem cycle pIdx)
    | other => .error s!"unknown fair_lasso prop '{other}'"
  return Json.mkObj [
    ("valid_lasso", toJson validLasso),
    ("valid_refutation", toJson validRef)
  ]

def handleDeadlockStem (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinLTS j
  let qArr ← parseBoolVec j "q" n
  let stem ← parseSteps j "stem" n
  let endIdx ← getNat j "end_state"
  let endState ← mkFin n endIdx "end_state"
  let validRef := checkDeadlockStemEventually g qArr.get stem endState
  return Json.mkObj [
    ("valid_refutation", toJson validRef)
  ]

def handleFairLtl (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinLTS j
  let F ← parseFairness j
  let prop ← getStr j "prop"
  let qArr ← parseBoolVec j "q" n
  let holds ← match prop with
    | "eventually" => .ok (evalEventuallyFair g F qArr.get)
    | "always_eventually" => .ok (evalAlwaysEventuallyFair g F qArr.get)
    | "eventually_always" => .ok (evalEventuallyAlwaysFair g F qArr.get)
    | "leads_to" => do
      let pArr ← parseBoolVec j "p" n
      .ok (evalLeadsToFair g F pArr.get qArr.get)
    | other => .error s!"unknown fair_ltl prop '{other}'"
  return Json.mkObj [
    ("holds", toJson holds)
  ]

def handleComposition (j : Json) : Except String Json := do
  let ⟨n1, A⟩ ← parseFinTS j "n1" "init1" "edges1"
  let ⟨n2, B⟩ ← parseFinTS j "n2" "init2" "edges2"
  let exit1Arr ← parseBoolVec j "exit1" n1
  let inv1Arr ← parseBoolVec j "inv1" n1
  let ended2Arr ← parseBoolVec j "ended2" n2
  let goal2Arr ← parseBoolVec j "goal2" n2
  let inv2Arr ← parseBoolVec j "inv2" n2
  let bridgeJson ← getArr j "bridge"
  let mut bridgeArr : Array (Fin n2) := #[]
  for x in bridgeJson do
    let idx ← x.getNat?
    bridgeArr := bridgeArr.push (← mkFin n2 idx "bridge")
  let bridgeSized ← mkSizedArray bridgeArr n1 "bridge"
  let exit1 := exit1Arr.get
  let inv1 := inv1Arr.get
  let ended2 := ended2Arr.get
  let goal2 := goal2Arr.get
  let inv2 := inv2Arr.get
  let bridge := bridgeSized.get
  let compSafe := checkCompositionalSafetyFast A B exit1 bridge inv1 inv2
  let compNS := checkCompositionalNoSoftlockFast A B exit1 bridge ended2 goal2
  let reach1 := evalReachVec A
  let efExit1 := evalEFVec A (BoolVec.ofFn exit1)
  let allReach1CanExit := finAll n1 (fun a => !reach1.get a || efExit1.get a)
  let linkOk := finAll n1 (fun a => !(reach1.get a && exit1 a) || B.init (bridge a))
  let mono := stitchFin A B exit1 bridge
  let monoInv : Fin (n1 + n2) → Bool := fun s =>
    if h : s.1 < n1 then inv1 ⟨s.1, h⟩ else inv2 ⟨s.1 - n1, by omega⟩
  let monoEnded : Fin (n1 + n2) → Bool := fun s =>
    if _ : s.1 < n1 then false else ended2 ⟨s.1 - n1, by omega⟩
  let monoGoal : Fin (n1 + n2) → Bool := fun s =>
    if _ : s.1 < n1 then false else goal2 ⟨s.1 - n1, by omega⟩
  let monoSafe := evalSafetyFast mono monoInv
  let monoNS := evalNoSoftlockFast mono monoEnded monoGoal
  return Json.mkObj [
    ("comp_safety", toJson compSafe),
    ("comp_no_softlock", toJson compNS),
    ("mono_safety", toJson monoSafe),
    ("mono_no_softlock", toJson monoNS),
    ("all_reach1_can_exit", toJson allReach1CanExit),
    ("link_ok", toJson linkOk)
  ]

def handleQuotientBisim (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinTS j "n" "init" "edges"
  let canonJson ← getArr j "canon"
  let mut canonArr : Array (Fin n) := #[]
  for x in canonJson do
    let idx ← x.getNat?
    canonArr := canonArr.push (← mkFin n idx "canon")
  let canonSized ← mkSizedArray canonArr n "canon"
  let predArr ← parseBoolVec j "pred" n
  let endedArr ← parseBoolVec j "ended" n
  let goalArr ← parseBoolVec j "goal" n
  let canon := canonSized.get
  let pred := predArr.get
  let ended := endedArr.get
  let goal := goalArr.get
  let liftOk := checkQuotientLift g canon
  let predInv := checkPredInvariant canon pred
  let endedInv := checkPredInvariant canon ended
  let goalInv := checkPredInvariant canon goal
  let concreteSafe := evalSafetyFast g pred
  let concreteNS := evalNoSoftlockFast g ended goal
  let mut qInitArr : SizedArray Bool n := SizedArray.replicate n false
  let mut qStepMat : SizedArray Bool (n * n) := SizedArray.replicate (n * n) false
  for s in [0:n] do
    if hs : s < n then
      let fs : Fin n := ⟨s, hs⟩
      let cs := canon fs
      if g.init fs then
        qInitArr := qInitArr.set cs true
      for s' in [0:n] do
        if hs' : s' < n then
          let fs' : Fin n := ⟨s', hs'⟩
          if g.step fs fs' then
            let cs' := canon fs'
            qStepMat := qStepMat.set (finPairIdx cs cs') true
  let qg : FinTS n := {
    init := qInitArr.get
    step := fun c c' => qStepMat.get (finPairIdx c c')
  }
  let quotSafe := evalSafetyFast qg pred
  let quotNS := evalNoSoftlockFast qg ended goal
  return Json.mkObj [
    ("lift_ok", toJson liftOk),
    ("pred_inv", toJson predInv),
    ("ended_inv", toJson endedInv),
    ("goal_inv", toJson goalInv),
    ("concrete_safe", toJson concreteSafe),
    ("quotient_safe", toJson quotSafe),
    ("concrete_no_softlock", toJson concreteNS),
    ("quotient_no_softlock", toJson quotNS)
  ]

def handleKernelOps (j : Json) : Except String Json := do
  let clampArr ← parseIntArrExact j "clamp" 3
  let cv := clampArr.get ⟨0, by decide⟩
  let clo := clampArr.get ⟨1, by decide⟩
  let chi := clampArr.get ⟨2, by decide⟩
  let addArr ← parseIntArrExact j "add" 2
  let aa := addArr.get ⟨0, by decide⟩
  let ab := addArr.get ⟨1, by decide⟩
  let subArr ← parseIntArrExact j "sub" 2
  let sa := subArr.get ⟨0, by decide⟩
  let sb := subArr.get ⟨1, by decide⟩
  let divArr ← parseIntArrExact j "div" 2
  let da := divArr.get ⟨0, by decide⟩
  let db := divArr.get ⟨1, by decide⟩
  let satAddArr ← parseIntArrExact j "sat_add" 4
  let saa := satAddArr.get ⟨0, by decide⟩
  let sab := satAddArr.get ⟨1, by decide⟩
  let salo := satAddArr.get ⟨2, by decide⟩
  let sahi := satAddArr.get ⟨3, by decide⟩
  let satSubArr ← parseIntArrExact j "sat_sub" 4
  let ssa := satSubArr.get ⟨0, by decide⟩
  let ssb := satSubArr.get ⟨1, by decide⟩
  let sslo := satSubArr.get ⟨2, by decide⟩
  let sshi := satSubArr.get ⟨3, by decide⟩
  let dStack ← getNat j "detour_stack"
  let dAddr ← getNat j "detour_addr"
  let navAdjJson ← getArr j "nav_adj"
  let navAdjArr ← parseNatArr navAdjJson "nav_adj"
  let navStart ← getNat j "nav_start"
  let navSteps ← getNat j "nav_steps"
  let bvStack : Mask64 := BitVec.ofNat 64 dStack
  let bvAddr : Mask64 := BitVec.ofNat 64 dAddr
  let navAdjFn : Nat → Mask64 := fun r =>
    if h : r < navAdjArr.size then BitVec.ofNat 64 navAdjArr[r] else 0#64
  let navReach := navReachIter navAdjFn (BitVec.ofNat 64 navStart) navSteps
  return Json.mkObj [
    ("clamp", toJson (clampInt cv clo chi)),
    ("add_safe", toJson (checkedAddSafeBV (BitVec.ofInt 64 aa) (BitVec.ofInt 64 ab))),
    ("sub_safe", toJson (checkedSubSafeBV (BitVec.ofInt 64 sa) (BitVec.ofInt 64 sb))),
    ("div_safe", toJson (checkedDivSafeBV (BitVec.ofInt 64 da) (BitVec.ofInt 64 db))),
    ("sat_add", toJson (satAddBounded saa sab salo sahi)),
    ("sat_sub", toJson (satSubBounded ssa ssb sslo sshi)),
    ("detour_canonical", toJson (canonicalStack bvStack)),
    ("detour_depth", toJson (detourDepth bvStack).toNat),
    ("detour_pushed", toJson (detourPush bvStack bvAddr).toNat),
    ("detour_top", toJson (detourTop bvStack).toNat),
    ("detour_popped", toJson (detourPop bvStack).toNat),
    ("nav_reach", toJson navReach.toNat)
  ]

def parseNatVec (j : Json) (k : String) (len : Nat) : Except String (SizedArray Nat len) := do
  let arr ← getArr j k
  let parsed ← parseNatArr arr k
  mkSizedArray parsed len s!"field '{k}'"

def handleKernelExtended (j : Json) : Except String Json := do
  let nodeId ← getNat j "node_id"
  let stmtIdx ← getNat j "stmt_idx"
  let rawRet ← getNat j "raw_ret"
  let mulArr ← parseIntArrExact j "mul" 4
  let ma := mulArr.get ⟨0, by decide⟩
  let mb := mulArr.get ⟨1, by decide⟩
  let mlo := mulArr.get ⟨2, by decide⟩
  let mhi := mulArr.get ⟨3, by decide⟩
  let pArr ← parseNatVec j "bs_p" 4
  let qArr ← parseNatVec j "bs_q" 4
  let mArr ← parseNatVec j "bs_m" 4
  let bsIdx ← getNat j "bs_idx"
  let ratArr ← parseNatVec j "rat_iv" 6
  let p : BitSet256 := ⟨
    BitVec.ofNat 64 (pArr.get ⟨0, by decide⟩),
    BitVec.ofNat 64 (pArr.get ⟨1, by decide⟩),
    BitVec.ofNat 64 (pArr.get ⟨2, by decide⟩),
    BitVec.ofNat 64 (pArr.get ⟨3, by decide⟩)
  ⟩
  let q : BitSet256 := ⟨
    BitVec.ofNat 64 (qArr.get ⟨0, by decide⟩),
    BitVec.ofNat 64 (qArr.get ⟨1, by decide⟩),
    BitVec.ofNat 64 (qArr.get ⟨2, by decide⟩),
    BitVec.ofNat 64 (qArr.get ⟨3, by decide⟩)
  ⟩
  let m : BitSet256 := ⟨
    BitVec.ofNat 64 (mArr.get ⟨0, by decide⟩),
    BitVec.ofNat 64 (mArr.get ⟨1, by decide⟩),
    BitVec.ofNat 64 (mArr.get ⟨2, by decide⟩),
    BitVec.ofNat 64 (mArr.get ⟨3, by decide⟩)
  ⟩
  let loN := ratArr.get ⟨0, by decide⟩
  let loD := ratArr.get ⟨1, by decide⟩
  let hiN := ratArr.get ⟨2, by decide⟩
  let hiD := ratArr.get ⟨3, by decide⟩
  let tN := ratArr.get ⟨4, by decide⟩
  let tD := ratArr.get ⟨5, by decide⟩
  return Json.mkObj [
    ("ret_valid", toJson (retAddrValid nodeId stmtIdx)),
    ("ret_enc", toJson (encodeRetAddrRaw nodeId stmtIdx)),
    ("ret_dec_node", toJson (decodeRetAddrNode rawRet)),
    ("ret_dec_stmt", toJson (decodeRetAddrStmt rawRet)),
    ("mul_safe", toJson (checkedMulSafe ma mb)),
    ("mul_in_bounds", toJson (checkedMulInBounds ma mb mlo mhi)),
    ("add_in_bounds", toJson (checkedAddInBounds ma mb mlo mhi)),
    ("sub_in_bounds", toJson (checkedSubInBounds ma mb mlo mhi)),
    ("bs_empty", toJson (bitset256IsEmpty p)),
    ("bs_contains", toJson (bitset256Contains p bsIdx)),
    ("bs_subset", toJson (bitset256Subset p q)),
    ("bs_intersects", toJson (bitset256Intersects p q)),
    ("bs_frame", toJson (bitset256FramePreserved p q m)),
    ("rat_in_unit", toJson (ratU64InUnit loN loD)),
    ("rat_le", toJson (ratU64Le loN loD hiN hiD)),
    ("rat_lt", toJson (ratU64Lt loN loD hiN hiD)),
    ("rat_eq", toJson (ratU64Eq loN loD hiN hiD)),
    ("rat_iv_valid", toJson (ratIntervalValidU64 loN loD hiN hiD)),
    ("rat_ge_verdict", toJson (ratIntervalGeVerdictU64 loN loD hiN hiD tN tD)),
    ("rat_le_verdict", toJson (ratIntervalLeVerdictU64 loN loD hiN hiD tN tD))
  ]

def handleDtmcRat (j : Json) : Except String Json := do
  let n ← getNat j "n"
  let initIdx ← getNat j "init"
  let initFin ← mkFin n initIdx "dtmc_rat.init"
  let targetArr ← parseBoolVec j "target" n
  let rowsJson ← getArr j "rows"
  let mut rowsArr : Array (List (Fin n × ExactRat)) := #[]
  for rj in rowsJson do
    let entries ← rj.getArr?
    let mut row : List (Fin n × ExactRat) := []
    for ej in entries do
      let triple ← ej.getArr?
      if triple.size != 3 then throw "dtmc_rat row entry must be [to, num, den]"
      let toIdx ← (← getAt triple 0 "dtmc_rat.entry").getNat?
      let num ← (← getAt triple 1 "dtmc_rat.entry").getInt?
      let den ← (← getAt triple 2 "dtmc_rat.entry").getNat?
      let toFin ← mkFin n toIdx "dtmc_rat.to"
      let r ← mkRat num den "dtmc_rat.prob"
      row := (toFin, r) :: row
    rowsArr := rowsArr.push row.reverse
  let rowsSized ← mkSizedArray rowsArr n "dtmc_rat.rows"
  let loRat ← mkRat (← getInt j "lo_num") (← getNat j "lo_den") "dtmc_rat.lo"
  let hiRat ← mkRat (← getInt j "hi_num") (← getNat j "hi_den") "dtmc_rat.hi"
  let target := targetArr.get
  let m : FinDtmc n := { init := initFin, rows := rowsSized.get }
  let canReachT := evalEFVec m.toFinTS (BoolVec.ofFn target)
  let mut unknownStates : Array (Fin n) := #[]
  let mut stateToUnk : SizedArray (Option Nat) n := SizedArray.replicate n none
  for i in [0:n] do
    if h : i < n then
      let fi : Fin n := ⟨i, h⟩
      if !target fi && canReachT.get fi then
        stateToUnk := stateToUnk.set fi (some unknownStates.size)
        unknownStates := unknownStates.push fi
  let k := unknownStates.size
  let mut mat : Array (Array ExactRat) := #[]
  let mut rhs : Array ExactRat := #[]
  for u in unknownStates do
    let mut row := Array.replicate k ExactRat.zero
    let some uCol := stateToUnk.get u
      | throw "internal error: unknown state missing linear-system column"
    row ← setAt row uCol ExactRat.one "dtmc_rat.diag"
    let mut bVal := ExactRat.zero
    for (v, p) in m.rows u do
      if target v then
        bVal := ExactRat.add bVal p
      else
        match stateToUnk.get v with
        | some vCol =>
          let cur ← getAt row vCol "dtmc_rat.offdiag"
          row ← setAt row vCol (ratSub cur p) "dtmc_rat.offdiagSet"
        | none => pure ()
    mat := mat.push row
    rhs := rhs.push bVal
  let sol ← solveLinearRat mat rhs
  let solSized ← mkSizedArray sol k "dtmc_rat.sol"
  let mut xArr : SizedArray ExactRat n := SizedArray.replicate n ExactRat.zero
  for i in [0:n] do
    if h : i < n then
      let s : Fin n := ⟨i, h⟩
      let val : ExactRat ←
        if target s then
          pure ExactRat.one
        else
          match stateToUnk.get s with
          | some idx =>
            if hidx : idx < k then
              pure (solSized.get ⟨idx, hidx⟩)
            else
              throw s!"internal error: solution index {idx} out of bounds for k={k}"
          | none => pure ExactRat.zero
      xArr := xArr.set s val
  let xFn := xArr.get
  let certOk := checkDtmcCert m target xFn
  let initProb := xFn initFin
  let isProb0 := !canReachT.get initFin
  let brackets := loRat.le initProb && initProb.le hiRat
  let zeroExactOk := !isProb0 || (loRat.eqv ExactRat.zero && hiRat.eqv ExactRat.zero)
  return Json.mkObj [
    ("cert_ok", toJson certOk),
    ("prob0", toJson isProb0),
    ("exact_num", toJson initProb.num),
    ("exact_den", toJson initProb.den),
    ("interval_brackets", toJson brackets),
    ("zero_exact_ok", toJson zeroExactOk)
  ]

def parseRatPair (j : Json) (ctx : String) : Except String ExactRat := do
  let pair ← j.getArr?
  if pair.size != 2 then
    throw s!"{ctx}: rational must be [num, den]"
  let num ← (← getAt pair 0 ctx).getInt?
  let den ← (← getAt pair 1 ctx).getNat?
  mkRat num den ctx

def parseRatVec (j : Json) (k : String) (len : Nat) : Except String (SizedArray ExactRat len) := do
  let arr ← getArr j k
  let parsed ← arr.mapM fun x => parseRatPair x k
  mkSizedArray parsed len s!"field '{k}'"

def parseFinGraph (j : Json) : Except String ((n : Nat) × FinGraph n) := do
  let n ← getNat j "n"
  let initArr ← parseBoolVec j "init" n
  let adjJson ← getArr j "adj"
  let mut adjArr : Array (List (Fin n)) := #[]
  for rowJson in adjJson do
    let nbrs ← rowJson.getArr?
    let mut row : List (Fin n) := []
    for nj in nbrs do
      let v ← nj.getNat?
      let fv ← mkFin n v "adj"
      row := fv :: row
    adjArr := adjArr.push row.reverse
  let adjSized ← mkSizedArray adjArr n "adj"
  let g : FinGraph n := {
    init := initArr.get
    adj := adjSized.get
  }
  return ⟨n, g⟩

def handleVerifyCert (j : Json) : Except String Json := do
  let certKind ← getStr j "cert_kind"
  match certKind with
  | "safety" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let propArr ← parseBoolVec j "prop" n
    let invArr ← parseBoolVec j "inv" n
    let valid := checkSafetyCert g propArr.get invArr.get
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "safety_refutation" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let propArr ← parseBoolVec j "prop" n
    let traceJson ← getArr j "trace"
    let mut trace : List (Fin n) := []
    for item in traceJson do
      let idx ← item.getNat?
      trace := (← mkFin n idx "safety_refutation.trace") :: trace
    let valid := checkSafetyRefutationCert g propArr.get trace.reverse
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "no_softlock" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let endedArr ← parseBoolVec j "ended" n
    let goalArr ← parseBoolVec j "goal" n
    let invArr ← parseBoolVec j "inv" n
    let winArr ← parseBoolVec j "win" n
    let rankArr ← parseNatVec j "rank" n
    let valid := checkNoSoftlockCert g
      endedArr.get goalArr.get invArr.get winArr.get rankArr.get
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "no_softlock_refutation" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let endedArr ← parseBoolVec j "ended" n
    let goalArr ← parseBoolVec j "goal" n
    let trapArr ← parseBoolVec j "trap" n
    let traceJson ← getArr j "trace"
    let mut trace : List (Fin n) := []
    for item in traceJson do
      let idx ← item.getNat?
      trace := (← mkFin n idx "no_softlock_refutation.trace") :: trace
    let valid := checkNoSoftlockRefutationCert g
      endedArr.get goalArr.get trapArr.get trace.reverse
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "deadlock_free" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let unlessArr ← parseBoolVec j "unless" n
    let invArr ← parseBoolVec j "inv" n
    let valid := checkDeadlockFreeCert g unlessArr.get invArr.get
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "deadlock_free_refutation" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let unlessArr ← parseBoolVec j "unless" n
    let traceJson ← getArr j "trace"
    let mut trace : List (Fin n) := []
    for item in traceJson do
      let idx ← item.getNat?
      trace := (← mkFin n idx "deadlock_free_refutation.trace") :: trace
    let valid := checkDeadlockFreeRefutationCert g unlessArr.get trace.reverse
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "mdp_sivi" | "mdp_sivi_refutation" =>
    let n ← getNat j "n"
    let initJson ← getArr j "init"
    let mut initList : List (Fin n) := []
    for item in initJson do
      let idx ← item.getNat?
      initList := (← mkFin n idx "mdp_sivi.init") :: initList
    let actsJson ← getArr j "actions"
    let mut actsArr : Array (List (List (Fin n × ExactRat))) := #[]
    for stateActsJson in actsJson do
      let stateActs ← stateActsJson.getArr?
      let mut sList : List (List (Fin n × ExactRat)) := []
      for actJson in stateActs do
        let entries ← actJson.getArr?
        let mut row : List (Fin n × ExactRat) := []
        for ej in entries do
          let triple ← ej.getArr?
          if triple.size != 3 then
            throw "mdp_sivi action transition must be [to, num, den]"
          let toIdx ← (← getAt triple 0 "mdp_sivi.entry").getNat?
          let num ← (← getAt triple 1 "mdp_sivi.entry").getInt?
          let den ← (← getAt triple 2 "mdp_sivi.entry").getNat?
          let toFin ← mkFin n toIdx "mdp_sivi.to"
          let r ← mkRat num den "mdp_sivi.prob"
          row := (toFin, r) :: row
        sList := row.reverse :: sList
      actsArr := actsArr.push sList.reverse
    let actsSized ← mkSizedArray actsArr n "mdp_sivi.actions"
    let targetArr ← parseBoolVec j "target" n
    let modeStr ← getStr j "mode"
    let mode ← match modeStr with
      | "max" => .ok MdpOptMode.max
      | "min" => .ok MdpOptMode.min
      | other => .error s!"mdp_sivi: unknown mode '{other}'"
    let loArr ← parseRatVec j "lo" n
    let hiArr ← parseRatVec j "hi" n
    let polArr ← parseNatVec j "policy" n
    let rankArr ← parseNatVec j "rank" n
    let threshold ← match j.getObjVal? "threshold" with
      | .error _ => .ok none
      | .ok Json.null => .ok none
      | .ok tj =>
        let opStr ← getStr tj "op"
        let op ← match opStr with
          | "ge" => .ok ThresholdOp.ge
          | "le" => .ok ThresholdOp.le
          | other => .error s!"mdp_sivi.threshold: unknown op '{other}'"
        let num ← getInt tj "num"
        let den ← getNat tj "den"
        let r ← mkRat num den "mdp_sivi.threshold"
        .ok (some (op, r))
    let mdp : FinMdp n := {
      init := initList.reverse
      actions := actsSized.get
    }
    let valid ←
      if certKind == "mdp_sivi" then
        .ok (checkMdpSiviCert mdp targetArr.get mode
          loArr.get hiArr.get polArr.get rankArr.get threshold)
      else
        match threshold with
        | none => .error "mdp_sivi_refutation requires a threshold"
        | some (op, thr) =>
          .ok (checkMdpSiviRefutationCert mdp targetArr.get mode
            loArr.get hiArr.get polArr.get rankArr.get op thr)
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "fair_lasso_refutation" =>
    let ⟨n, g⟩ ← parseFinLTS j
    let F ← parseFairness j
    let prop ← getStr j "prop"
    let qArr ← parseBoolVec j "q" n
    let stem ← parseSteps j "stem" n
    let cycle ← parseSteps j "cycle" n
    let valid ← match prop with
      | "eventually" => .ok (checkFairLassoEventually g F qArr.get stem cycle)
      | "always_eventually" => .ok (checkFairLassoAlwaysEventually g F qArr.get stem cycle)
      | "eventually_always" => .ok (checkFairLassoEventuallyAlways g F qArr.get stem cycle)
      | "leads_to" => do
        let pArr ← parseBoolVec j "p" n
        let pIdx ← getNat j "p_idx"
        .ok (checkFairLassoLeadsTo g F pArr.get qArr.get stem cycle pIdx)
      | other => .error s!"fair_lasso_refutation: unknown prop '{other}'"
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "deadlock_stem_refutation" =>
    let ⟨n, g⟩ ← parseFinLTS j
    let prop ← getStr j "prop"
    let qArr ← parseBoolVec j "q" n
    let stem ← parseSteps j "stem" n
    let endIdx ← getNat j "end_state"
    let endState ← mkFin n endIdx "deadlock_stem_refutation.end_state"
    let valid ← match prop with
      | "eventually" => .ok (checkDeadlockStemEventually g qArr.get stem endState)
      | "leads_to" => do
        let pArr ← parseBoolVec j "p" n
        let pIdx ← getNat j "p_idx"
        .ok (checkDeadlockStemLeadsTo g pArr.get qArr.get stem endState pIdx)
      | other => .error s!"deadlock_stem_refutation: unknown prop '{other}'"
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "forward_absorption" =>
    let n ← getNat j "n"
    let m ← getNat j "m"
    let alphaArr ← parseRatVec j "alpha" n
    let alphaAbsArr ← parseRatVec j "alpha_abs" m
    let qJson ← getArr j "q_edges"
    let mut qArr : Array (List (Fin n × ExactRat)) := #[]
    for rowJson in qJson do
      let entries ← rowJson.getArr?
      let mut row : List (Fin n × ExactRat) := []
      for ej in entries do
        let triple ← ej.getArr?
        if triple.size != 3 then
          throw "forward_absorption.q_edges entry must be [to, num, den]"
        let toIdx ← (← getAt triple 0 "forward_absorption.q").getNat?
        let num ← (← getAt triple 1 "forward_absorption.q").getInt?
        let den ← (← getAt triple 2 "forward_absorption.q").getNat?
        row := (← mkFin n toIdx "forward_absorption.q.to", ← mkRat num den "forward_absorption.q.prob") :: row
      qArr := qArr.push row.reverse
    let qSized ← mkSizedArray qArr n "forward_absorption.q_edges"
    let rJson ← getArr j "r_edges"
    let mut rArr : Array (List (Fin m × ExactRat)) := #[]
    for rowJson in rJson do
      let entries ← rowJson.getArr?
      let mut row : List (Fin m × ExactRat) := []
      for ej in entries do
        let triple ← ej.getArr?
        if triple.size != 3 then
          throw "forward_absorption.r_edges entry must be [cat, num, den]"
        let catIdx ← (← getAt triple 0 "forward_absorption.r").getNat?
        let num ← (← getAt triple 1 "forward_absorption.r").getInt?
        let den ← (← getAt triple 2 "forward_absorption.r").getNat?
        row := (← mkFin m catIdx "forward_absorption.r.cat", ← mkRat num den "forward_absorption.r.prob") :: row
      rArr := rArr.push row.reverse
    let rSized ← mkSizedArray rArr n "forward_absorption.r_edges"
    let nuArr ← parseRatVec j "nu" n
    let accArr ← parseRatVec j "acc" m
    let remVal ← parseRatPair (← getField j "rem") "forward_absorption.rem"
    let claimLoArr ← parseRatVec j "claim_lo" m
    let claimHiArr ← parseRatVec j "claim_hi" m
    let chain : FinAbsorbingChain n m := {
      alpha := alphaArr.get
      alphaAbs := alphaAbsArr.get
      qEdges := qSized.get
      rEdges := rSized.get
    }
    let valid := checkForwardCert chain
      nuArr.get accArr.get remVal claimLoArr.get claimHiArr.get
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | other => throw s!"verify_cert: unknown cert_kind '{other}'"

def dispatch (j : Json) : Except String Json := do
  let kind ← getStr j "kind"
  match kind with
  | "ctl" => handleCtl j
  | "no_softlock" => handleNoSoftlock j
  | "fair_lasso" => handleFairLasso j
  | "deadlock_stem" => handleDeadlockStem j
  | "fair_ltl" => handleFairLtl j
  | "composition" => handleComposition j
  | "quotient_bisim" => handleQuotientBisim j
  | "kernel_ops" => handleKernelOps j
  | "kernel_extended" => handleKernelExtended j
  | "dtmc_rat" => handleDtmcRat j
  | "verify_cert" => handleVerifyCert j
  | other => throw s!"unknown query kind '{other}'"

end JaquayOracleCli

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let input ← stdin.readToEnd
  let parsed := Json.parse input
  match parsed with
  | .error err =>
    IO.println (Json.mkObj [("ok", toJson false), ("error", toJson s!"JSON parse error: {err}")]).compress
    return 1
  | .ok root =>
    let run : Except String Json := do
      let queries ← JaquayOracleCli.getArr root "queries"
      let mut results : Array Json := #[]
      for q in queries do
        results := results.push (← JaquayOracleCli.dispatch q)
      return Json.mkObj [("ok", toJson true), ("results", toJson results)]
    match run with
    | .ok out =>
      IO.println out.compress
      return 0
    | .error err =>
      IO.println (Json.mkObj [("ok", toJson false), ("error", toJson err)]).compress
      return 1
