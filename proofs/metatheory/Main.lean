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

instance : Inhabited ExactRat := ⟨ExactRat.zero⟩

/-! ## Strict JSON Extraction Helpers (Fail-Closed on Malformed Inputs) -/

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

def parseBoolVec (j : Json) (k : String) (n : Nat) : Except String (Array Bool) := do
  let arr ← getArr j k
  if arr.size != n then
    throw s!"field '{k}': expected length {n}, got {arr.size}"
  arr.mapM fun x => x.getBool?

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

def parseFinTS (j : Json) (nKey initKey edgesKey : String) :
    Except String ((n : Nat) × FinTS n) := do
  let n ← getNat j nKey
  let initArr ← parseBoolVec j initKey n
  let edgeArr ← getArr j edgesKey
  let mut mat : Array Bool := Array.replicate (n * n) false
  for e in edgeArr do
    let pair ← e.getArr?
    if pair.size != 2 then
      throw s!"{edgesKey}: edge must have length 2"
    let u ← pair[0]!.getNat?
    let v ← pair[1]!.getNat?
    let _ ← mkFin n u edgesKey
    let _ ← mkFin n v edgesKey
    mat := mat.set! (u * n + v) true
  let g : FinTS n := {
    init := fun s => initArr[s.1]!
    step := fun u v => mat[u.1 * n + v.1]!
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
    let u ← triple[0]!.getNat?
    let a ← triple[1]!.getNat?
    let v ← triple[2]!.getNat?
    let fu ← mkFin n u "edges.u"
    let fv ← mkFin n v "edges.v"
    edges := (fu, a, fv) :: edges
  let g : FinLTS n := {
    init := fun s => initArr[s.1]!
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
    let s ← pair[0]!.getNat?
    let a ← pair[1]!.getNat?
    let fs ← mkFin n s k
    out := (fs, a) :: out
  return out.reverse

partial def parseCtlFormula (numAtoms : Nat) (j : Json) : Except String (CtlFormula numAtoms) := do
  let op ← getStr j "op"
  match op with
  | "atom" =>
    let idx ← getNat j "id"
    if h : idx < numAtoms then
      return .atom ⟨idx, h⟩
    else
      throw s!"ctl atom id {idx} out of bounds for numAtoms={numAtoms}"
  | "not" => return .not (← parseCtlFormula numAtoms (← getField j "a"))
  | "and" => return .and (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | "or" => return .or (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | "implies" => return .implies (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | "ex" => return .ex (← parseCtlFormula numAtoms (← getField j "a"))
  | "ax" => return .ax (← parseCtlFormula numAtoms (← getField j "a"))
  | "ef" => return .ef (← parseCtlFormula numAtoms (← getField j "a"))
  | "ag" => return .ag (← parseCtlFormula numAtoms (← getField j "a"))
  | "af" => return .af (← parseCtlFormula numAtoms (← getField j "a"))
  | "eg" => return .eg (← parseCtlFormula numAtoms (← getField j "a"))
  | "eu" => return .eu (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | "au" => return .au (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | "ew" => return .ew (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | "aw" => return .aw (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | "er" => return .er (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | "ar" => return .ar (← parseCtlFormula numAtoms (← getField j "a")) (← parseCtlFormula numAtoms (← getField j "b"))
  | other => throw s!"unknown CTL op '{other}'"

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
    `Oracle.checkDtmcCert` before being accepted! -/
def solveLinearRat (mat : Array (Array ExactRat)) (rhs : Array ExactRat) :
    Except String (Array ExactRat) := do
  let k := mat.size
  if k == 0 then
    return #[]
  let mut a := mat
  let mut b := rhs
  for col in [0:k] do
    -- Find non-zero pivot row >= col
    let mut pivOpt : Option Nat := none
    for r in [col:k] do
      if !(a[r]![col]!.eqv ExactRat.zero) then
        pivOpt := some r
        break
    let some piv := pivOpt | throw s!"singular DTMC linear system at column {col}"
    if piv != col then
      let tmpRow := a[col]!
      a := a.set! col a[piv]!
      a := a.set! piv tmpRow
      let tmpB := b[col]!
      b := b.set! col b[piv]!
      b := b.set! piv tmpB
    let pval := a[col]![col]!
    -- Normalize pivot row
    let mut row := a[col]!
    for c in [col:k] do
      row := row.set! c (← ratDiv row[c]! pval)
    a := a.set! col row
    b := b.set! col (← ratDiv b[col]! pval)
    -- Eliminate column in all other rows
    for r in [0:k] do
      if r != col then
        let factor := a[r]![col]!
        if !(factor.eqv ExactRat.zero) then
          let mut rrow := a[r]!
          for c in [col:k] do
            rrow := rrow.set! c (ratSub rrow[c]! (ExactRat.mul factor row[c]!))
          a := a.set! r rrow
          b := b.set! r (ratSub b[r]! (ExactRat.mul factor b[col]!))
  return b

/-! ## Query Handlers -/

def handleCtl (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinTS j "n" "init" "edges"
  let atomsJson ← getArr j "atoms"
  let numAtoms := atomsJson.size
  let mut atomRows : Array (Array Bool) := #[]
  for rowJ in atomsJson do
    let row ← rowJ.getArr?
    if row.size != n then
      throw s!"ctl atom row expected length {n}, got {row.size}"
    atomRows := atomRows.push (← row.mapM fun x => x.getBool?)
  let formula ← parseCtlFormula numAtoms (← getField j "formula")
  let atomVecs : Array (BoolVec n) := atomRows.map fun row =>
    BoolVec.ofFn (fun s => row[s.1]!)
  let atomsFn : Fin numAtoms → BoolVec n := fun aid =>
    if h : aid.1 < atomVecs.size then atomVecs[aid.1] else BoolVec.ofFn (fun _ => false)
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
  let ended : Fin n → Bool := fun s => endedArr[s.1]!
  let goal : Fin n → Bool := fun s => goalArr[s.1]!
  let holds := evalNoSoftlockFast g ended goal
  let reach := evalReachVec g
  let canGoal := evalEFVec g (BoolVec.ofFn goal)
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
  let qFn : Fin n → Bool := fun s => qArr[s.1]!
  let stem ← parseSteps j "stem" n
  let cycle ← parseSteps j "cycle" n
  let validLasso := checkFairLasso g F stem cycle
  let validRef ← match prop with
    | "eventually" => .ok (checkFairLassoEventually g F qFn stem cycle)
    | "always_eventually" => .ok (checkFairLassoAlwaysEventually g F qFn stem cycle)
    | "eventually_always" => .ok (checkFairLassoEventuallyAlways g F qFn stem cycle)
    | "leads_to" => do
      let pArr ← parseBoolVec j "p" n
      let pFn : Fin n → Bool := fun s => pArr[s.1]!
      let pIdx ← getNat j "p_idx"
      .ok (checkFairLassoLeadsTo g F pFn qFn stem cycle pIdx)
    | other => .error s!"unknown fair_lasso prop '{other}'"
  return Json.mkObj [
    ("valid_lasso", toJson validLasso),
    ("valid_refutation", toJson validRef)
  ]

def handleDeadlockStem (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinLTS j
  let qArr ← parseBoolVec j "q" n
  let qFn : Fin n → Bool := fun s => qArr[s.1]!
  let stem ← parseSteps j "stem" n
  let endIdx ← getNat j "end_state"
  let endState ← mkFin n endIdx "end_state"
  let validRef := checkDeadlockStemEventually g qFn stem endState
  return Json.mkObj [
    ("valid_refutation", toJson validRef)
  ]

def handleFairLtl (j : Json) : Except String Json := do
  let ⟨n, g⟩ ← parseFinLTS j
  let F ← parseFairness j
  let prop ← getStr j "prop"
  let qArr ← parseBoolVec j "q" n
  let qFn : Fin n → Bool := fun s => qArr[s.1]!
  let holds ← match prop with
    | "eventually" => .ok (evalEventuallyFair g F qFn)
    | "always_eventually" => .ok (evalAlwaysEventuallyFair g F qFn)
    | "eventually_always" => .ok (evalEventuallyAlwaysFair g F qFn)
    | "leads_to" => do
      let pArr ← parseBoolVec j "p" n
      let pFn : Fin n → Bool := fun s => pArr[s.1]!
      .ok (evalLeadsToFair g F pFn qFn)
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
  if bridgeJson.size != n1 then
    throw s!"bridge: expected length {n1}, got {bridgeJson.size}"
  let mut bridgeArr : Array (Fin n2) := #[]
  for x in bridgeJson do
    let idx ← x.getNat?
    bridgeArr := bridgeArr.push (← mkFin n2 idx "bridge")
  let exit1 : Fin n1 → Bool := fun a => exit1Arr[a.1]!
  let inv1 : Fin n1 → Bool := fun a => inv1Arr[a.1]!
  let ended2 : Fin n2 → Bool := fun b => ended2Arr[b.1]!
  let goal2 : Fin n2 → Bool := fun b => goal2Arr[b.1]!
  let inv2 : Fin n2 → Bool := fun b => inv2Arr[b.1]!
  let bridge : Fin n1 → Fin n2 ←
    if hsz : bridgeArr.size = n1 then
      pure (fun a => bridgeArr[a.1]'(by omega))
    else
      throw "internal error: bridge array size mismatch"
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
  if canonJson.size != n then
    throw s!"canon: expected length {n}, got {canonJson.size}"
  let mut canonArr : Array (Fin n) := #[]
  for x in canonJson do
    let idx ← x.getNat?
    canonArr := canonArr.push (← mkFin n idx "canon")
  let predArr ← parseBoolVec j "pred" n
  let endedArr ← parseBoolVec j "ended" n
  let goalArr ← parseBoolVec j "goal" n
  let canon : Fin n → Fin n :=
    if hsz : canonArr.size = n then
      fun s => canonArr[s.1]'(by omega)
    else
      fun s => s
  let pred : Fin n → Bool := fun s => predArr[s.1]!
  let ended : Fin n → Bool := fun s => endedArr[s.1]!
  let goal : Fin n → Bool := fun s => goalArr[s.1]!
  let liftOk := checkQuotientLift g canon
  let predInv := checkPredInvariant canon pred
  let endedInv := checkPredInvariant canon ended
  let goalInv := checkPredInvariant canon goal
  let concreteSafe := evalSafetyFast g pred
  let concreteNS := evalNoSoftlockFast g ended goal
  -- Build finite quotient transition system over `Fin n` matching `Reduction.quotientTS`
  -- Materialized into flat arrays so `evalSafetyFast`/`evalNoSoftlockFast` run in O(n^3) microseconds.
  let mut qInitArr : Array Bool := Array.replicate n false
  let mut qStepMat : Array Bool := Array.replicate (n * n) false
  for s in [0:n] do
    if hs : s < n then
      let fs : Fin n := ⟨s, hs⟩
      let cs := (canon fs).1
      if g.init fs then
        qInitArr := qInitArr.set! cs true
      for s' in [0:n] do
        if hs' : s' < n then
          let fs' : Fin n := ⟨s', hs'⟩
          if g.step fs fs' then
            let cs' := (canon fs').1
            qStepMat := qStepMat.set! (cs * n + cs') true
  let qg : FinTS n := {
    init := fun c => qInitArr[c.1]!
    step := fun c c' => qStepMat[c.1 * n + c'.1]!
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
  let clampArr ← getArr j "clamp"
  if clampArr.size != 3 then throw "clamp expects [v, lo, hi]"
  let cv ← clampArr[0]!.getInt?
  let clo ← clampArr[1]!.getInt?
  let chi ← clampArr[2]!.getInt?
  let addArr ← getArr j "add"
  let aa ← addArr[0]!.getInt?; let ab ← addArr[1]!.getInt?
  let subArr ← getArr j "sub"
  let sa ← subArr[0]!.getInt?; let sb ← subArr[1]!.getInt?
  let divArr ← getArr j "div"
  let da ← divArr[0]!.getInt?; let db ← divArr[1]!.getInt?
  let satAddArr ← getArr j "sat_add"
  let saa ← satAddArr[0]!.getInt?; let sab ← satAddArr[1]!.getInt?
  let salo ← satAddArr[2]!.getInt?; let sahi ← satAddArr[3]!.getInt?
  let satSubArr ← getArr j "sat_sub"
  let ssa ← satSubArr[0]!.getInt?; let ssb ← satSubArr[1]!.getInt?
  let sslo ← satSubArr[2]!.getInt?; let sshi ← satSubArr[3]!.getInt?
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

def handleKernelExtended (j : Json) : Except String Json := do
  let nodeId ← getNat j "node_id"
  let stmtIdx ← getNat j "stmt_idx"
  let rawRet ← getNat j "raw_ret"
  let mulArr ← getArr j "mul"
  if mulArr.size != 4 then throw "mul expects [a, b, lo, hi]"
  let ma ← mulArr[0]!.getInt?; let mb ← mulArr[1]!.getInt?
  let mlo ← mulArr[2]!.getInt?; let mhi ← mulArr[3]!.getInt?
  let pArr ← parseNatArr (← getArr j "bs_p") "bs_p"
  let qArr ← parseNatArr (← getArr j "bs_q") "bs_q"
  let mArr ← parseNatArr (← getArr j "bs_m") "bs_m"
  if pArr.size != 4 || qArr.size != 4 || mArr.size != 4 then
    throw "bs_p, bs_q, bs_m must each have length 4"
  let bsIdx ← getNat j "bs_idx"
  let ratArr ← parseNatArr (← getArr j "rat_iv") "rat_iv"
  if ratArr.size != 6 then throw "rat_iv expects [lo_n, lo_d, hi_n, hi_d, t_n, t_d]"
  let p : BitSet256 := ⟨BitVec.ofNat 64 pArr[0]!, BitVec.ofNat 64 pArr[1]!, BitVec.ofNat 64 pArr[2]!, BitVec.ofNat 64 pArr[3]!⟩
  let q : BitSet256 := ⟨BitVec.ofNat 64 qArr[0]!, BitVec.ofNat 64 qArr[1]!, BitVec.ofNat 64 qArr[2]!, BitVec.ofNat 64 qArr[3]!⟩
  let m : BitSet256 := ⟨BitVec.ofNat 64 mArr[0]!, BitVec.ofNat 64 mArr[1]!, BitVec.ofNat 64 mArr[2]!, BitVec.ofNat 64 mArr[3]!⟩
  let loN := ratArr[0]!; let loD := ratArr[1]!
  let hiN := ratArr[2]!; let hiD := ratArr[3]!
  let tN := ratArr[4]!; let tD := ratArr[5]!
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
  if rowsJson.size != n then
    throw s!"dtmc_rat.rows: expected length {n}, got {rowsJson.size}"
  let mut rowsArr : Array (List (Fin n × ExactRat)) := #[]
  for rj in rowsJson do
    let entries ← rj.getArr?
    let mut row : List (Fin n × ExactRat) := []
    for ej in entries do
      let triple ← ej.getArr?
      if triple.size != 3 then throw "dtmc_rat row entry must be [to, num, den]"
      let toIdx ← triple[0]!.getNat?
      let num ← triple[1]!.getInt?
      let den ← triple[2]!.getNat?
      let toFin ← mkFin n toIdx "dtmc_rat.to"
      let r ← mkRat num den "dtmc_rat.prob"
      row := (toFin, r) :: row
    rowsArr := rowsArr.push row.reverse
  let loRat ← mkRat (← getInt j "lo_num") (← getNat j "lo_den") "dtmc_rat.lo"
  let hiRat ← mkRat (← getInt j "hi_num") (← getNat j "hi_den") "dtmc_rat.hi"
  let target : Fin n → Bool := fun s => targetArr[s.1]!
  let m : FinDtmc n := { init := initFin, rows := fun s => rowsArr[s.1]! }
  let canReachT := evalEFVec m.toFinTS (BoolVec.ofFn target)
  -- Partition states into: target (=1), prob0 (=0), and unknowns (solve linear system)
  let mut unknownStates : Array (Fin n) := #[]
  let mut stateToUnk : Array (Option Nat) := Array.replicate n none
  for i in [0:n] do
    if h : i < n then
      let fi : Fin n := ⟨i, h⟩
      if !target fi && canReachT.get fi then
        stateToUnk := stateToUnk.set! i (some unknownStates.size)
        unknownStates := unknownStates.push fi
  let k := unknownStates.size
  let mut mat : Array (Array ExactRat) := #[]
  let mut rhs : Array ExactRat := #[]
  for u in unknownStates do
    let mut row := Array.replicate k ExactRat.zero
    let uCol := stateToUnk[u.1]!.get!
    row := row.set! uCol ExactRat.one
    let mut bVal := ExactRat.zero
    for (v, p) in m.rows u do
      if target v then
        bVal := ExactRat.add bVal p
      else
        match stateToUnk[v.1]! with
        | some vCol => row := row.set! vCol (ratSub row[vCol]! p)
        | none => pure () -- Prob0 contributes 0
    mat := mat.push row
    rhs := rhs.push bVal
  let sol ← solveLinearRat mat rhs
  let xArr : Array ExactRat := Array.ofFn fun (s : Fin n) =>
    if target s then ExactRat.one
    else
      match stateToUnk[s.1]! with
      | some idx => sol[idx]!
      | none => ExactRat.zero
  let xFn : Fin n → ExactRat := fun s => xArr[s.1]!
  -- Result-check with the LEAN-PROVED `Oracle.checkDtmcCert`!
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
  let num ← pair[0]!.getInt?
  let den ← pair[1]!.getNat?
  mkRat num den ctx

def parseRatVec (j : Json) (k : String) (len : Nat) : Except String (Array ExactRat) := do
  let arr ← getArr j k
  if arr.size != len then
    throw s!"field '{k}': expected length {len}, got {arr.size}"
  arr.mapM fun x => parseRatPair x k

def parseNatVec (j : Json) (k : String) (len : Nat) : Except String (Array Nat) := do
  let arr ← getArr j k
  if arr.size != len then
    throw s!"field '{k}': expected length {len}, got {arr.size}"
  parseNatArr arr k

def parseFinGraph (j : Json) : Except String ((n : Nat) × FinGraph n) := do
  let n ← getNat j "n"
  let initArr ← parseBoolVec j "init" n
  let adjJson ← getArr j "adj"
  if adjJson.size != n then
    throw s!"adj: expected length {n}, got {adjJson.size}"
  let mut adjArr : Array (List (Fin n)) := #[]
  for rowJson in adjJson do
    let nbrs ← rowJson.getArr?
    let mut row : List (Fin n) := []
    for nj in nbrs do
      let v ← nj.getNat?
      let fv ← mkFin n v "adj"
      row := fv :: row
    adjArr := adjArr.push row.reverse
  let g : FinGraph n := {
    init := fun s => initArr[s.1]!
    adj := fun s => adjArr[s.1]!
  }
  return ⟨n, g⟩

def handleVerifyCert (j : Json) : Except String Json := do
  let certKind ← getStr j "cert_kind"
  match certKind with
  | "safety" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let propArr ← parseBoolVec j "prop" n
    let invArr ← parseBoolVec j "inv" n
    let valid := checkSafetyCert g (fun s => propArr[s.1]!) (fun s => invArr[s.1]!)
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "safety_refutation" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let propArr ← parseBoolVec j "prop" n
    let traceJson ← getArr j "trace"
    let mut trace : List (Fin n) := []
    for item in traceJson do
      let idx ← item.getNat?
      trace := (← mkFin n idx "safety_refutation.trace") :: trace
    let valid := checkSafetyRefutationCert g (fun s => propArr[s.1]!) trace.reverse
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "no_softlock" =>
    let ⟨n, g⟩ ← parseFinGraph j
    let endedArr ← parseBoolVec j "ended" n
    let goalArr ← parseBoolVec j "goal" n
    let invArr ← parseBoolVec j "inv" n
    let winArr ← parseBoolVec j "win" n
    let rankArr ← parseNatVec j "rank" n
    let valid := checkNoSoftlockCert g
      (fun s => endedArr[s.1]!) (fun s => goalArr[s.1]!)
      (fun s => invArr[s.1]!) (fun s => winArr[s.1]!)
      (fun s => rankArr[s.1]!)
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "mdp_sivi" =>
    let n ← getNat j "n"
    let initJson ← getArr j "init"
    let mut initList : List (Fin n) := []
    for item in initJson do
      let idx ← item.getNat?
      initList := (← mkFin n idx "mdp_sivi.init") :: initList
    let actsJson ← getArr j "actions"
    if actsJson.size != n then
      throw s!"mdp_sivi.actions: expected length {n}, got {actsJson.size}"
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
          let toIdx ← triple[0]!.getNat?
          let num ← triple[1]!.getInt?
          let den ← triple[2]!.getNat?
          let toFin ← mkFin n toIdx "mdp_sivi.to"
          let r ← mkRat num den "mdp_sivi.prob"
          row := (toFin, r) :: row
        sList := row.reverse :: sList
      actsArr := actsArr.push sList.reverse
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
      actions := fun s => actsArr[s.1]!
    }
    let valid := checkMdpSiviCert mdp (fun s => targetArr[s.1]!) mode
      (fun s => loArr[s.1]!) (fun s => hiArr[s.1]!)
      (fun s => polArr[s.1]!) (fun s => rankArr[s.1]!) threshold
    return Json.mkObj [("cert_kind", toJson certKind), ("valid", toJson valid)]
  | "forward_absorption" =>
    let n ← getNat j "n"
    let m ← getNat j "m"
    let alphaArr ← parseRatVec j "alpha" n
    let alphaAbsArr ← parseRatVec j "alpha_abs" m
    let qJson ← getArr j "q_edges"
    if qJson.size != n then
      throw s!"forward_absorption.q_edges: expected length {n}, got {qJson.size}"
    let mut qArr : Array (List (Fin n × ExactRat)) := #[]
    for rowJson in qJson do
      let entries ← rowJson.getArr?
      let mut row : List (Fin n × ExactRat) := []
      for ej in entries do
        let triple ← ej.getArr?
        if triple.size != 3 then
          throw "forward_absorption.q_edges entry must be [to, num, den]"
        let toIdx ← triple[0]!.getNat?
        let num ← triple[1]!.getInt?
        let den ← triple[2]!.getNat?
        row := (← mkFin n toIdx "forward_absorption.q.to", ← mkRat num den "forward_absorption.q.prob") :: row
      qArr := qArr.push row.reverse
    let rJson ← getArr j "r_edges"
    if rJson.size != n then
      throw s!"forward_absorption.r_edges: expected length {n}, got {rJson.size}"
    let mut rArr : Array (List (Fin m × ExactRat)) := #[]
    for rowJson in rJson do
      let entries ← rowJson.getArr?
      let mut row : List (Fin m × ExactRat) := []
      for ej in entries do
        let triple ← ej.getArr?
        if triple.size != 3 then
          throw "forward_absorption.r_edges entry must be [cat, num, den]"
        let catIdx ← triple[0]!.getNat?
        let num ← triple[1]!.getInt?
        let den ← triple[2]!.getNat?
        row := (← mkFin m catIdx "forward_absorption.r.cat", ← mkRat num den "forward_absorption.r.prob") :: row
      rArr := rArr.push row.reverse
    let nuArr ← parseRatVec j "nu" n
    let accArr ← parseRatVec j "acc" m
    let remVal ← parseRatPair (← getField j "rem") "forward_absorption.rem"
    let claimLoArr ← parseRatVec j "claim_lo" m
    let claimHiArr ← parseRatVec j "claim_hi" m
    let chain : FinAbsorbingChain n m := {
      alpha := fun s => alphaArr[s.1]!
      alphaAbs := fun k => alphaAbsArr[k.1]!
      qEdges := fun s => qArr[s.1]!
      rEdges := fun s => rArr[s.1]!
    }
    let valid := checkForwardCert chain
      (fun s => nuArr[s.1]!)
      (fun k => accArr[k.1]!) remVal
      (fun k => claimLoArr[k.1]!) (fun k => claimHiArr[k.1]!)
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
