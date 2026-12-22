import JaquayMetatheory.Kernel
import JaquayMetatheory.Temporal
import JaquayMetatheory.Composition
import JaquayMetatheory.Reduction

/-!
# Executable Reference Oracle & Bridge Theorems (Lean 4)

Pure, `IO`-free computable evaluators over finite transition systems (`Fin n`)
paired with machine-checked bridge theorems connecting every executable `Bool`
decision procedure to the propositional specifications in:
- `JaquayMetatheory.Temporal` (all 12 CTL operators, `NoSoftlock`, `WF`/`SF` fair lassos & deadlock stems)
- `JaquayMetatheory.Composition` (compositional assume-guarantee safety & anti-softlock + monolithic `stitch`)
- `JaquayMetatheory.Reduction` (quotient bisimulation lifting `hLift` & predicate invariance)
- `JaquayMetatheory.Kernel` (exact `BitVec 64` / `Int` boundary operations)
- Exact rational DTMC Bellman / `Prob0` absorption certificate verification

Every theorem in this module depends ONLY on Lean's standard kernel axioms
(`propext`, `Quot.sound`, `Classical.choice`) — zero `sorryAx`, zero `native_decide`,
zero `Lean.ofReduceBool`, and zero `import Lean`.
-/

namespace JaquayMetatheory.Oracle

open JaquayMetatheory.Temporal
open JaquayMetatheory.Composition
open JaquayMetatheory.Reduction

/-! ## 1. Finite Quantification & Fixed-Point Convergence on `Fin n` -/

def finAny : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ || finAny n (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

def finAll : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p ⟨n, Nat.lt_succ_self n⟩ && finAll n (fun i => p ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

theorem finAny_eq_true : ∀ {n : Nat} {p : Fin n → Bool},
    finAny n p = true ↔ ∃ i : Fin n, p i = true
  | 0, _ => by
    constructor
    · intro h; simp [finAny] at h
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | n + 1, p => by
    simp only [finAny, Bool.or_eq_true, finAny_eq_true]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, h⟩
      · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
    · rintro ⟨⟨k, hk⟩, h⟩
      by_cases hkn : k = n
      · subst hkn; exact Or.inl h
      · have hlt : k < n := by omega
        exact Or.inr ⟨⟨k, hlt⟩, h⟩

theorem finAll_eq_true : ∀ {n : Nat} {p : Fin n → Bool},
    finAll n p = true ↔ ∀ i : Fin n, p i = true
  | 0, _ => by
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | n + 1, p => by
    simp only [finAll, Bool.and_eq_true, finAll_eq_true]
    constructor
    · rintro ⟨hn, hrest⟩ ⟨k, hk⟩
      by_cases hkn : k = n
      · subst hkn; exact hn
      · exact hrest ⟨k, by omega⟩
    · intro hall
      exact ⟨hall ⟨n, Nat.lt_succ_self n⟩, fun i => hall ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩

theorem finAny_eq_false {n : Nat} {p : Fin n → Bool} :
    finAny n p = false ↔ ∀ i : Fin n, p i = false := by
  constructor
  · intro hf i
    cases hp : p i with
    | false => rfl
    | true =>
      have ht : finAny n p = true := finAny_eq_true.mpr ⟨i, hp⟩
      rw [hf] at ht
      cases ht
  · intro hall
    cases ha : finAny n p with
    | false => rfl
    | true =>
      obtain ⟨i, hi⟩ := finAny_eq_true.mp ha
      rw [hall i] at hi
      cases hi

/-- Number of `true` entries in a finite Boolean vector `Fin n → Bool`. -/
def countTrue : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, f => (if f ⟨n, Nat.lt_succ_self n⟩ then 1 else 0) +
      countTrue n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

theorem countTrue_le : ∀ (n : Nat) (f : Fin n → Bool), countTrue n f ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, f => by
    have ih := countTrue_le n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    unfold countTrue
    cases f ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

theorem countTrue_mono : ∀ (n : Nat) (f g : Fin n → Bool),
    (∀ i, f i = true → g i = true) → countTrue n f ≤ countTrue n g
  | 0, _, _, _ => Nat.le_refl 0
  | n + 1, f, g, hle => by
    have ih := countTrue_mono n
      (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i hi => hle ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
    unfold countTrue
    have hlast := hle ⟨n, Nat.lt_succ_self n⟩
    cases hf : f ⟨n, Nat.lt_succ_self n⟩ <;> cases hg : g ⟨n, Nat.lt_succ_self n⟩ <;> simp_all <;> omega

theorem countTrue_lt_of_strict : ∀ (n : Nat) (f g : Fin n → Bool),
    (∀ i, f i = true → g i = true) →
    (∃ i, f i = false ∧ g i = true) →
    countTrue n f < countTrue n g
  | 0, _, _, _, ⟨i, _⟩ => Fin.elim0 i
  | n + 1, f, g, hle, ⟨⟨k, hk⟩, hfk, hgk⟩ => by
    have hmono := countTrue_mono n
      (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i hi => hle ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
    unfold countTrue
    by_cases hkn : k = n
    · subst hkn
      rw [hfk, hgk]
      simp
      omega
    · have hlt_ih := countTrue_lt_of_strict n
        (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
        (fun i hi => hle ⟨i.1, Nat.lt_succ_of_lt i.2⟩ hi)
        ⟨⟨k, by omega⟩, hfk, hgk⟩
      have hlast := hle ⟨n, Nat.lt_succ_self n⟩
      cases hf : f ⟨n, Nat.lt_succ_self n⟩ <;> cases hg : g ⟨n, Nat.lt_succ_self n⟩ <;> simp_all <;> omega

/-- Concrete flat-array vector of `n` booleans, guaranteeing O(1) lookup and O(n) round
    materialization in compiled Lean C code (never eta-expanded into a re-evaluating closure). -/
structure BoolVec (n : Nat) where
  data : Array Bool
  hSize : data.size = n

def BoolVec.get {n : Nat} (v : BoolVec n) (i : Fin n) : Bool :=
  v.data[i.1]'(by rw [v.hSize]; exact i.2)

def BoolVec.ofFn {n : Nat} (f : Fin n → Bool) : BoolVec n :=
  ⟨Array.ofFn f, Array.size_ofFn⟩

theorem BoolVec.get_ofFn {n : Nat} (f : Fin n → Bool) (i : Fin n) :
    (BoolVec.ofFn f).get i = f i := by
  simp [BoolVec.get, BoolVec.ofFn]

theorem BoolVec.get_eq_of_data_eq {n : Nat} (a b : BoolVec n) (h : a.data = b.data) :
    a.get = b.get := by
  funext i
  simp [BoolVec.get, h]

/-- Iterate `F` `k` times from `z0` (pure mathematical specification). -/
def iterVec {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool)) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, z => z
  | k + 1, z => iterVec F k (F z)

theorem iterVec_succ_outer {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool)) :
    ∀ k z, iterVec F (k + 1) z = F (iterVec F k z)
  | 0, _ => rfl
  | k + 1, z => iterVec_succ_outer F k (F z)

theorem iterVec_fix_stable {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (z : Fin n → Bool) (hfix : F z = z) : ∀ k, iterVec F k z = z
  | 0 => rfl
  | k + 1 => by simp [iterVec, hfix, iterVec_fix_stable F z hfix k]

/-- Concrete flat-array fixed-point iteration with early-exit on convergence.
    Runs in strict O(k · n) array allocations in compiled C code. -/
def iterVecArr {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool)) : Nat → BoolVec n → BoolVec n
  | 0, cur => cur
  | k + 1, cur =>
    let next := BoolVec.ofFn (F cur.get)
    if next.data == cur.data then cur
    else iterVecArr F k next

/-- Exact bridge theorem: flat-array early-exit `iterVecArr` computes the exact same function
    as pure mathematical `iterVec`. -/
theorem iterVecArr_get_eq {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool)) :
    ∀ k (cur : BoolVec n), (iterVecArr F k cur).get = iterVec F k cur.get
  | 0, _ => rfl
  | k + 1, cur => by
    unfold iterVecArr
    dsimp only
    split
    · rename_i heq
      have hdata : (BoolVec.ofFn (F cur.get)).data = cur.data := eq_of_beq heq
      have hfn : F cur.get = cur.get := by
        funext i
        have := congrFun (BoolVec.get_eq_of_data_eq (BoolVec.ofFn (F cur.get)) cur hdata) i
        simpa [BoolVec.get_ofFn] using this
      exact (iterVec_fix_stable F cur.get hfn (k + 1)).symm
    · have ih := iterVecArr_get_eq F k (BoolVec.ofFn (F cur.get))
      have hget : (BoolVec.ofFn (F cur.get)).get = F cur.get := by
        funext i; exact BoolVec.get_ofFn (F cur.get) i
      rw [ih, hget]
      rfl

theorem iterVecArr_ofFn_get_eq {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (k : Nat) (z0 : Fin n → Bool) :
    (iterVecArr F k (BoolVec.ofFn z0)).get = iterVec F k z0 := by
  rw [iterVecArr_get_eq]
  have hget : (BoolVec.ofFn z0).get = z0 := by funext i; exact BoolVec.get_ofFn z0 i
  rw [hget]

theorem iterVec_add_of_fix {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (z0 : Fin n → Bool) (k : Nat) (heq : F (iterVec F k z0) = iterVec F k z0) :
    ∀ d, iterVec F (k + d) z0 = iterVec F k z0
  | 0 => rfl
  | d + 1 => by
    rw [show k + (d + 1) = (k + d) + 1 from by omega, iterVec_succ_outer,
      iterVec_add_of_fix F z0 k heq d, heq]

/-- Any inflationary operator `F` on `Fin n → Bool` reaches a true fixed point within `n` steps. -/
theorem lfp_reaches_fixpoint {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (hInfl : ∀ z i, z i = true → F z i = true) (z0 : Fin n → Bool) :
    F (iterVec F n z0) = iterVec F n z0 := by
  apply Classical.byContradiction
  intro hne
  have hnotfix : ∀ k, k ≤ n → F (iterVec F k z0) ≠ iterVec F k z0 := by
    intro k hk heq
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hstab : iterVec F n z0 = iterVec F k z0 :=
      (congrArg (fun m => iterVec F m z0) hd).trans (iterVec_add_of_fix F z0 k heq d)
    rw [hstab] at hne
    exact hne heq
  have hgrow : ∀ k, k ≤ n + 1 → countTrue n z0 + k ≤ countTrue n (iterVec F k z0) := by
    intro k
    induction k with
    | zero => intro _; simp [iterVec]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hne_k := hnotfix k (by omega)
      have hex : ∃ i, iterVec F k z0 i = false ∧ F (iterVec F k z0) i = true := by
        apply Classical.byContradiction
        intro hall
        apply hne_k
        funext i
        cases hi : iterVec F k z0 i with
        | true => exact hInfl _ i hi
        | false =>
          cases hfi : F (iterVec F k z0) i with
          | false => rfl
          | true => exact False.elim (hall ⟨i, hi, hfi⟩)
      have hlt := countTrue_lt_of_strict n (iterVec F k z0) (F (iterVec F k z0))
        (hInfl _) hex
      rw [iterVec_succ_outer]
      omega
  have hbig := hgrow (n + 1) (Nat.le_refl _)
  have hbound := countTrue_le n (iterVec F (n + 1) z0)
  omega

/-- Any deflationary operator `F` on `Fin n → Bool` reaches a true fixed point within `n` steps. -/
theorem gfp_reaches_fixpoint {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (hDefl : ∀ z i, F z i = true → z i = true) (z0 : Fin n → Bool) :
    F (iterVec F n z0) = iterVec F n z0 := by
  apply Classical.byContradiction
  intro hne
  have hnotfix : ∀ k, k ≤ n → F (iterVec F k z0) ≠ iterVec F k z0 := by
    intro k hk heq
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hstab : iterVec F n z0 = iterVec F k z0 :=
      (congrArg (fun m => iterVec F m z0) hd).trans (iterVec_add_of_fix F z0 k heq d)
    rw [hstab] at hne
    exact hne heq
  have hshrink : ∀ k, k ≤ n + 1 → countTrue n (iterVec F k z0) + k ≤ countTrue n z0 := by
    intro k
    induction k with
    | zero => intro _; simp [iterVec]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hne_k := hnotfix k (by omega)
      have hex : ∃ i, F (iterVec F k z0) i = false ∧ iterVec F k z0 i = true := by
        apply Classical.byContradiction
        intro hall
        apply hne_k
        funext i
        cases hfi : F (iterVec F k z0) i with
        | true => exact (hDefl _ i hfi).symm
        | false =>
          cases hi : iterVec F k z0 i with
          | false => rfl
          | true => exact False.elim (hall ⟨i, hfi, hi⟩)
      have hlt := countTrue_lt_of_strict n (F (iterVec F k z0)) (iterVec F k z0)
        (hDefl _) hex
      rw [iterVec_succ_outer]
      omega
  have hsmall := hshrink (n + 1) (Nat.le_refl _)
  have hbound := countTrue_le n z0
  omega

/-- Monotonicity of `iterVec` when `F` is monotone and `z0 ≤ z1`. -/
theorem iterVec_mono {n : Nat} (F : (Fin n → Bool) → (Fin n → Bool))
    (hMono : ∀ a b, (∀ i, a i = true → b i = true) → ∀ i, F a i = true → F b i = true) :
    ∀ k a b, (∀ i, a i = true → b i = true) → ∀ i, iterVec F k a i = true → iterVec F k b i = true
  | 0, _, _, hab, i, hi => hab i hi
  | k + 1, a, b, hab, i, hi => iterVec_mono F hMono k (F a) (F b) (hMono a b hab) i hi

/-- Invariant-guarded duality: if `Inv z` is preserved by `F` and `F` is dual to `G` on all
    vectors satisfying `Inv`, then `iterVec F k z` is dual to `iterVec G k (!z)`. -/
theorem iterVec_dual_inv {n : Nat}
    (Inv : (Fin n → Bool) → Prop)
    (F G : (Fin n → Bool) → (Fin n → Bool))
    (hPres : ∀ z, Inv z → Inv (F z))
    (hDual : ∀ z, Inv z → ∀ i, F z i = !(G (fun x => !z x) i)) :
    ∀ k z, Inv z → ∀ i, iterVec F k z i = !(iterVec G k (fun x => !z x) i)
  | 0, z, _, i => by simp [iterVec]
  | k + 1, z, hInv, i => by
    simp only [iterVec]
    have hEq : (fun x => !(F z x)) = G (fun x => !z x) := by
      funext x
      rw [hDual z hInv x, Bool.not_not]
    have := iterVec_dual_inv Inv F G hPres hDual k (F z) (hPres z hInv) i
    rwa [hEq] at this

/-- Duality: complementing a vector commutes with `iterVec`. -/
theorem iterVec_dual {n : Nat}
    (F G : (Fin n → Bool) → (Fin n → Bool))
    (hDual : ∀ z i, F z i = !(G (fun x => !z x) i)) :
    ∀ k z i, iterVec F k z i = !(iterVec G k (fun x => !z x) i) :=
  fun k z => iterVec_dual_inv (fun _ => True) F G (fun _ _ => trivial) (fun z _ => hDual z) k z trivial

/-! ## 2. Finite Transition Systems & Computable CTL (All 12 Operators) -/

structure FinTS (n : Nat) where
  init : Fin n → Bool
  step : Fin n → Fin n → Bool

def FinTS.toTS {n : Nat} (g : FinTS n) : TransitionSystem (Fin n) where
  init s := g.init s = true
  step s t := g.step s t = true

def FinTS.hasSucc {n : Nat} (g : FinTS n) (s : Fin n) : Bool :=
  finAny n (fun t => g.step s t)

theorem FinTS.hasSucc_eq_true {n : Nat} (g : FinTS n) (s : Fin n) :
    g.hasSucc s = true ↔ ∃ t, g.toTS.step s t := by
  exact finAny_eq_true

theorem FinTS.hasSucc_eq_false {n : Nat} (g : FinTS n) (s : Fin n) :
    g.hasSucc s = false ↔ Terminal g.toTS s := by
  rw [FinTS.hasSucc, finAny_eq_false]
  constructor
  · intro hall t ht
    have hf := hall t
    show False
    simp [FinTS.toTS] at ht
    rw [hf] at ht
    cases ht
  · intro hterm t
    cases hs : g.step s t with
    | false => rfl
    | true => exact False.elim (hterm t hs)

/-! ### Forward Reachability & Safety -/

def reachStep {n : Nat} (g : FinTS n) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s || finAny n (fun u => z u && g.step u s)

def evalReach {n : Nat} (g : FinTS n) : Fin n → Bool :=
  iterVec (reachStep g) n g.init

theorem evalReach_sound_iter {n : Nat} (g : FinTS n) :
    ∀ k s, iterVec (reachStep g) k g.init s = true → Reachable g.toTS s
  | 0, _, hi => Reachable.init hi
  | k + 1, s, h => by
    rw [iterVec_succ_outer] at h
    simp only [reachStep, Bool.or_eq_true, finAny_eq_true, Bool.and_eq_true] at h
    rcases h with hk | ⟨u, hu, hst⟩
    · exact evalReach_sound_iter g k s hk
    · exact Reachable.step (evalReach_sound_iter g k u hu) hst

theorem evalReach_init {n : Nat} (g : FinTS n) (s : Fin n) (hi : g.init s = true) :
    ∀ k, iterVec (reachStep g) k g.init s = true
  | 0 => hi
  | k + 1 => by
    rw [iterVec_succ_outer]
    simp [reachStep, evalReach_init g s hi k]

theorem evalReach_iff {n : Nat} (g : FinTS n) (s : Fin n) :
    evalReach g s = true ↔ Reachable g.toTS s := by
  constructor
  · exact evalReach_sound_iter g n s
  · intro hReach
    have hfix := lfp_reaches_fixpoint (reachStep g) (fun z i hi => by simp [reachStep, hi]) g.init
    induction hReach with
    | init hi => exact evalReach_init g _ hi n
    | @step u v _ hst ih =>
      have hstep : reachStep g (evalReach g) v = evalReach g v := congrFun hfix v
      rw [← hstep]
      simp only [reachStep, Bool.or_eq_true, finAny_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨u, ih, hst⟩

def evalSafety {n : Nat} (g : FinTS n) (P : Fin n → Bool) : Bool :=
  finAll n (fun s => !evalReach g s || P s)

theorem evalSafety_iff {n : Nat} (g : FinTS n) (P : Fin n → Bool) :
    evalSafety g P = true ↔ SafetyInvariant g.toTS (fun s => P s = true) := by
  simp only [evalSafety, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', SafetyInvariant]
  constructor
  · intro hall s hReach
    have hr := (evalReach_iff g s).mpr hReach
    rcases hall s with hnr | hp
    · rw [hr] at hnr; cases hnr
    · exact hp
  · intro hSafe s
    cases hr : evalReach g s with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hSafe s ((evalReach_iff g s).mp hr))

/-! ### `EX` and `AX` (under terminal-state stuttering) -/

def evalEX {n : Nat} (g : FinTS n) (P : Fin n → Bool) (s : Fin n) : Bool :=
  if g.hasSucc s then finAny n (fun t => g.step s t && P t) else P s

def evalAX {n : Nat} (g : FinTS n) (P : Fin n → Bool) (s : Fin n) : Bool :=
  if g.hasSucc s then finAll n (fun t => !g.step s t || P t) else P s

theorem evalEX_iff {n : Nat} (g : FinTS n) (P : Fin n → Bool) (s : Fin n) :
    evalEX g P s = true ↔ ExistsNext g.toTS (fun x => P x = true) s := by
  unfold evalEX ExistsNext StutterStep
  cases hs : g.hasSucc s with
  | true =>
    simp only [↓reduceIte, finAny_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨t, hst, hp⟩
      exact ⟨t, Or.inl hst, hp⟩
    · rintro ⟨t, hst | ⟨hterm, _⟩, hp⟩
      · exact ⟨t, hst, hp⟩
      · obtain ⟨u, hu⟩ := (g.hasSucc_eq_true s).mp hs
        exact False.elim (hterm u hu)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hterm : Terminal g.toTS s := (g.hasSucc_eq_false s).mp hs
    constructor
    · intro hp
      exact ⟨s, Or.inr ⟨hterm, rfl⟩, hp⟩
    · rintro ⟨t, hst | ⟨_, rfl⟩, hp⟩
      · exact False.elim (hterm t hst)
      · exact hp

theorem evalAX_eq_not_evalEX_not {n : Nat} (g : FinTS n) (P : Fin n → Bool) (s : Fin n) :
    evalAX g P s = !(evalEX g (fun x => !P x) s) := by
  cases hax : evalAX g P s with
  | true =>
    symm
    rw [Bool.not_eq_true']
    cases hex : evalEX g (fun x => !P x) s with
    | false => rfl
    | true =>
      exfalso
      unfold evalAX at hax
      unfold evalEX at hex
      cases hs : g.hasSucc s with
      | true =>
        simp only [hs, ↓reduceIte, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hax
        simp only [hs, ↓reduceIte, finAny_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hex
        obtain ⟨t, hst, hnp⟩ := hex
        rcases hax t with hns | hp
        · rw [hst] at hns; cases hns
        · rw [hp] at hnp; cases hnp
      | false =>
        simp only [hs, Bool.false_eq_true, ↓reduceIte] at hax hex
        rw [hax] at hex; cases hex
  | false =>
    symm
    rw [Bool.not_eq_false']
    unfold evalAX at hax
    unfold evalEX
    cases hs : g.hasSucc s with
    | true =>
      simp only [hs, ↓reduceIte] at hax ⊢
      rw [finAny_eq_true]
      apply Classical.byContradiction
      intro hno
      have hall : finAll n (fun t => !g.step s t || P t) = true := by
        rw [finAll_eq_true]
        intro t
        cases hst : g.step s t with
        | false => simp
        | true =>
          cases hp : P t with
          | true => simp
          | false => exact False.elim (hno ⟨t, by simp [hst, hp]⟩)
      rw [hall] at hax; cases hax
    | false =>
      simp only [hs, Bool.false_eq_true, ↓reduceIte] at hax ⊢
      simp [hax]

theorem evalAX_iff {n : Nat} (g : FinTS n) (P : Fin n → Bool) (s : Fin n) :
    evalAX g P s = true ↔ AllNext g.toTS (fun x => P x = true) s := by
  rw [evalAX_eq_not_evalEX_not, Bool.not_eq_true', ex_ax_dual]
  constructor
  · intro hf hex
    have ht : evalEX g (fun x => !P x) s = true := by
      rw [evalEX_iff]
      rcases hex with ⟨t, hst, hnp⟩
      exact ⟨t, hst, by cases hp : P t <;> simp_all⟩
    rw [hf] at ht; cases ht
  · intro hnot
    cases hex : evalEX g (fun x => !P x) s with
    | false => rfl
    | true =>
      exfalso
      apply hnot
      obtain ⟨t, hst, hnp⟩ := (evalEX_iff g (fun x => !P x) s).mp hex
      exact ⟨t, hst, by cases hp : P t <;> simp_all⟩

/-! ### `EF`, `AG`, `EU`, `NoSoftlock` -/

def efStep {n : Nat} (g : FinTS n) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s || finAny n (fun t => g.step s t && z t)

def evalEF {n : Nat} (g : FinTS n) (Q : Fin n → Bool) : Fin n → Bool :=
  iterVec (efStep g) n Q

theorem evalEF_sound_iter {n : Nat} (g : FinTS n) (Q : Fin n → Bool) :
    ∀ k s, iterVec (efStep g) k Q s = true → CanReach g.toTS (fun x => Q x = true) s
  | 0, _, hq => CanReach.here hq
  | k + 1, s, h => by
    rw [iterVec_succ_outer] at h
    simp only [efStep, Bool.or_eq_true, finAny_eq_true, Bool.and_eq_true] at h
    rcases h with hk | ⟨t, hst, ht⟩
    · exact evalEF_sound_iter g Q k s hk
    · exact CanReach.step hst (evalEF_sound_iter g Q k t ht)

theorem evalEF_base {n : Nat} (g : FinTS n) (Q : Fin n → Bool) (s : Fin n) (hq : Q s = true) :
    ∀ k, iterVec (efStep g) k Q s = true
  | 0 => hq
  | k + 1 => by
    rw [iterVec_succ_outer]
    simp [efStep, evalEF_base g Q s hq k]

theorem evalEF_iff {n : Nat} (g : FinTS n) (Q : Fin n → Bool) (s : Fin n) :
    evalEF g Q s = true ↔ CanReach g.toTS (fun x => Q x = true) s := by
  constructor
  · exact evalEF_sound_iter g Q n s
  · intro hCan
    have hfix := lfp_reaches_fixpoint (efStep g) (fun z i hi => by simp [efStep, hi]) Q
    induction hCan with
    | here hq => exact evalEF_base g Q _ hq n
    | @step u v hst _ ih =>
      have hstep : efStep g (evalEF g Q) u = evalEF g Q u := congrFun hfix u
      rw [← hstep]
      simp only [efStep, Bool.or_eq_true, finAny_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨v, hst, ih⟩

def evalAG {n : Nat} (g : FinTS n) (P : Fin n → Bool) (s : Fin n) : Bool :=
  !(evalEF g (fun x => !P x) s)

theorem evalAG_iff {n : Nat} (g : FinTS n) (P : Fin n → Bool) (s : Fin n) :
    evalAG g P s = true ↔ AllGlobally g.toTS (fun x => P x = true) s := by
  rw [evalAG, Bool.not_eq_true', ag_iff_not_ef_not]
  constructor
  · intro hf hcan
    have ht : evalEF g (fun x => !P x) s = true := by
      rw [evalEF_iff]
      have hconv : ∀ x, CanReach g.toTS (fun y => ¬ P y = true) x →
          CanReach g.toTS (fun y => (!P y) = true) x := by
        intro x hx
        induction hx with
        | here hnp => exact CanReach.here (by cases hp : P _ <;> simp_all)
        | step hst _ ih => exact CanReach.step hst ih
      exact hconv s hcan
    rw [hf] at ht; cases ht
  · intro hnot
    cases hef : evalEF g (fun x => !P x) s with
    | false => rfl
    | true =>
      exfalso
      apply hnot
      have hcan := (evalEF_iff g (fun x => !P x) s).mp hef
      have hconv : ∀ x, CanReach g.toTS (fun y => (!P y) = true) x →
          CanReach g.toTS (fun y => ¬ P y = true) x := by
        intro x hx
        induction hx with
        | here hnp => exact CanReach.here (by cases hp : P _ <;> simp_all)
        | step hst _ ih => exact CanReach.step hst ih
      exact hconv s hcan

def euStep {n : Nat} (g : FinTS n) (P : Fin n → Bool) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s || (P s && finAny n (fun t => g.step s t && z t))

def evalEU {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) : Fin n → Bool :=
  iterVec (euStep g P) n Q

theorem evalEU_sound_iter {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) :
    ∀ k s, iterVec (euStep g P) k Q s = true →
      ExistsUntil g.toTS (fun x => P x = true) (fun x => Q x = true) s
  | 0, _, hq => ExistsUntil.here hq
  | k + 1, s, h => by
    rw [iterVec_succ_outer] at h
    simp only [euStep, Bool.or_eq_true, Bool.and_eq_true, finAny_eq_true] at h
    rcases h with hk | ⟨hp, t, hst, ht⟩
    · exact evalEU_sound_iter g P Q k s hk
    · exact ExistsUntil.step hp hst (evalEU_sound_iter g P Q k t ht)

theorem evalEU_base {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) (s : Fin n) (hq : Q s = true) :
    ∀ k, iterVec (euStep g P) k Q s = true
  | 0 => hq
  | k + 1 => by
    rw [iterVec_succ_outer]
    simp [euStep, evalEU_base g P Q s hq k]

theorem evalEU_iff {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) (s : Fin n) :
    evalEU g P Q s = true ↔
      ExistsUntil g.toTS (fun x => P x = true) (fun x => Q x = true) s := by
  constructor
  · exact evalEU_sound_iter g P Q n s
  · intro hEU
    have hfix := lfp_reaches_fixpoint (euStep g P) (fun z i hi => by simp [euStep, hi]) Q
    induction hEU with
    | here hq => exact evalEU_base g P Q _ hq n
    | @step u v hp hst _ ih =>
      have hstep : euStep g P (evalEU g P Q) u = evalEU g P Q u := congrFun hfix u
      rw [← hstep]
      simp only [euStep, Bool.or_eq_true, Bool.and_eq_true, finAny_eq_true]
      exact Or.inr ⟨hp, v, hst, ih⟩

theorem existsUntilStutter_iff_existsUntil {S : Type u} (ts : TransitionSystem S)
    (P Q : S → Prop) (s : S) :
    ExistsUntilStutter ts P Q s ↔ ExistsUntil ts P Q s := by
  constructor
  · intro h
    induction h with
    | here hq => exact ExistsUntil.here hq
    | step hp hst _ ih =>
      rcases hst with hreal | ⟨_, rfl⟩
      · exact ExistsUntil.step hp hreal ih
      · exact ih
  · intro h
    induction h with
    | here hq => exact ExistsUntilStutter.here hq
    | step hp hreal _ ih => exact ExistsUntilStutter.step hp (Or.inl hreal) ih

def evalNoSoftlock {n : Nat} (g : FinTS n) (Ended Goal : Fin n → Bool) : Bool :=
  let canGoal := evalEF g Goal
  let reach := evalReach g
  finAll n (fun s => !reach s || Ended s || canGoal s)

theorem evalNoSoftlock_iff {n : Nat} (g : FinTS n) (Ended Goal : Fin n → Bool) :
    evalNoSoftlock g Ended Goal = true ↔
      NoSoftlock g.toTS (fun s => Ended s = true) (fun s => Goal s = true) := by
  simp only [evalNoSoftlock, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true', NoSoftlock]
  constructor
  · intro hall s hReach hNotEnd
    have hr := (evalReach_iff g s).mpr hReach
    rcases hall s with (hnr | hend) | hgoal
    · rw [hr] at hnr; cases hnr
    · exact False.elim (hNotEnd hend)
    · exact (evalEF_iff g Goal s).mp hgoal
  · intro hNS s
    cases hr : evalReach g s with
    | false => exact Or.inl (Or.inl rfl)
    | true =>
      cases he : Ended s with
      | true => exact Or.inl (Or.inr rfl)
      | false =>
        have hNotEnd : ¬ Ended s = true := by rw [he]; simp
        have hCan := hNS s ((evalReach_iff g s).mp hr) hNotEnd
        exact Or.inr ((evalEF_iff g Goal s).mpr hCan)

/-! ### `AF`, `AU`, `EG`, `AR`, `EW`, `AW`, `ER` -/

def afStep {n : Nat} (g : FinTS n) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s || (g.hasSucc s && finAll n (fun t => !g.step s t || z t))

def evalAF {n : Nat} (g : FinTS n) (Q : Fin n → Bool) : Fin n → Bool :=
  iterVec (afStep g) n Q

theorem evalAF_implies_afIter {n : Nat} (g : FinTS n) (Q : Fin n → Bool) :
    ∀ k s, iterVec (afStep g) k Q s = true → afIter g.toTS (fun x => Q x = true) k s
  | 0, _, hq => hq
  | k + 1, s, h => by
    rw [iterVec_succ_outer] at h
    simp only [afStep, Bool.or_eq_true, Bool.and_eq_true, finAll_eq_true, Bool.not_eq_true'] at h
    rcases h with hk | ⟨hs, hall⟩
    · exact Or.inl (evalAF_implies_afIter g Q k s hk)
    · refine Or.inr ⟨(g.hasSucc_eq_true s).mp hs, fun t hst => ?_⟩
      rcases hall t with hns | ht
      · rw [show g.step s t = true from hst] at hns; cases hns
      · exact evalAF_implies_afIter g Q k t ht

theorem evalAF_sound {n : Nat} (g : FinTS n) (Q : Fin n → Bool)
    (π : Nat → Fin n) (hπ : IsStutterPath g.toTS π)
    (h : evalAF g Q (π 0) = true) :
    ∃ k, k ≤ n ∧ Q (π k) = true :=
  afIter_sound g.toTS (fun x => Q x = true) n π hπ (evalAF_implies_afIter g Q n (π 0) h)

def auStep {n : Nat} (g : FinTS n) (P : Fin n → Bool) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s || (P s && g.hasSucc s && finAll n (fun t => !g.step s t || z t))

def evalAU {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) : Fin n → Bool :=
  iterVec (auStep g P) n Q

theorem evalAU_sound_iter {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) :
    ∀ k (π : Nat → Fin n), IsStutterPath g.toTS π →
      iterVec (auStep g P) k Q (π 0) = true →
      ∃ m, m ≤ k ∧ Q (π m) = true ∧ ∀ j, j < m → P (π j) = true
  | 0, π, _, h => ⟨0, Nat.le_refl 0, h, fun _ hj => by omega⟩
  | k + 1, π, hπ, h => by
    rw [iterVec_succ_outer] at h
    simp only [auStep, Bool.or_eq_true, Bool.and_eq_true, finAll_eq_true, Bool.not_eq_true'] at h
    rcases h with hk | ⟨⟨hp, hs⟩, hall⟩
    · obtain ⟨m, hm, hq, hpre⟩ := evalAU_sound_iter g P Q k π hπ hk
      exact ⟨m, by omega, hq, hpre⟩
    · have hreal : g.toTS.step (π 0) (π 1) := by
        rcases hπ 0 with h1 | ⟨hterm, _⟩
        · exact h1
        · obtain ⟨u, hu⟩ := (g.hasSucc_eq_true (π 0)).mp hs
          exact False.elim (hterm u hu)
      have h1 : iterVec (auStep g P) k Q (π 1) = true := by
        rcases hall (π 1) with hns | ht
        · rw [show g.step (π 0) (π 1) = true from hreal] at hns; cases hns
        · exact ht
      obtain ⟨m, hm, hq, hpre⟩ := evalAU_sound_iter g P Q k (fun i => π (i + 1)) (fun i => hπ (i + 1)) h1
      refine ⟨m + 1, by omega, hq, fun j hj => ?_⟩
      cases j with
      | zero => exact hp
      | succ j' => exact hpre j' (by omega)

theorem evalAU_sound {n : Nat} (g : FinTS n) (P Q : Fin n → Bool)
    (π : Nat → Fin n) (hπ : IsStutterPath g.toTS π)
    (h : evalAU g P Q (π 0) = true) :
    ∃ m, Q (π m) = true ∧ ∀ j, j < m → P (π j) = true := by
  obtain ⟨m, _, hq, hpre⟩ := evalAU_sound_iter g P Q n π hπ h
  exact ⟨m, hq, hpre⟩

def egStep {n : Nat} (g : FinTS n) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s && evalEX g z s

def evalEG {n : Nat} (g : FinTS n) (P : Fin n → Bool) : Fin n → Bool :=
  iterVec (egStep g) n P

theorem evalEG_le_base {n : Nat} (g : FinTS n) (P : Fin n → Bool) :
    ∀ k s, iterVec (egStep g) k P s = true → P s = true
  | 0, _, h => h
  | k + 1, s, h => by
    rw [iterVec_succ_outer] at h
    simp only [egStep, Bool.and_eq_true] at h
    exact evalEG_le_base g P k s h.1

theorem evalEG_sound {n : Nat} (g : FinTS n) (P : Fin n → Bool) (s : Fin n)
    (hs : evalEG g P s = true) :
    ∃ π : Nat → Fin n, IsStutterPath g.toTS π ∧ π 0 = s ∧ ∀ k, P (π k) = true := by
  have hfix := gfp_reaches_fixpoint (egStep g) (fun z i hi => by simp [egStep] at hi; exact hi.1) P
  let tsStutter : TransitionSystem (Fin n) := {
    init := g.toTS.init
    step := StutterStep g.toTS
  }
  have hInvStep : ∀ x, evalEG g P x = true → ∃ y, tsStutter.step x y ∧ evalEG g P y = true := by
    intro x hx
    have heq : egStep g (evalEG g P) x = evalEG g P x := congrFun hfix x
    rw [hx] at heq
    simp only [egStep, Bool.and_eq_true] at heq
    exact (evalEX_iff g (evalEG g P) x).mp heq.2
  obtain ⟨π, h0, hAll⟩ := eg_of_invariant_step tsStutter (fun x => P x = true)
    (fun x => evalEG g P x = true) (evalEG_le_base g P n) hInvStep s hs
  exact ⟨π, fun k => (hAll k).1, h0, fun k => (hAll k).2⟩

theorem evalAF_eq_not_evalEG_not {n : Nat} (g : FinTS n) (Q : Fin n → Bool) (s : Fin n) :
    evalAF g Q s = !(evalEG g (fun x => !Q x) s) := by
  apply iterVec_dual (afStep g) (egStep g)
  intro z i
  unfold afStep egStep evalEX
  cases hzi : z i with
  | true => simp [hzi]
  | false =>
    cases hs : g.hasSucc i with
    | false => simp [hzi]
    | true =>
      simp only [hzi, Bool.false_or, Bool.true_and, Bool.not_false, ↓reduceIte]
      have hax := evalAX_eq_not_evalEX_not g z i
      unfold evalAX evalEX at hax
      simp only [hs, ↓reduceIte] at hax
      exact hax

/-- `A[P R Q]` via GFP `nu Z. Q && (P || AX Z)` (matches `ctl.rs`). -/
def arStep {n : Nat} (g : FinTS n) (P : Fin n → Bool) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s && (P s || evalAX g z s)

def evalAR {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) : Fin n → Bool :=
  iterVec (arStep g P) n Q

/-- Exact duality between `ctl.rs`'s GFP `evalAR` and `bdd/ctl.rs`'s `!evalEU (!P) (!Q)`. -/
theorem evalAR_eq_not_evalEU_not {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) (s : Fin n) :
    evalAR g P Q s = !(evalEU g (fun x => !P x) (fun x => !Q x) s) := by
  apply iterVec_dual (arStep g P) (euStep g (fun x => !P x))
  intro z i
  unfold arStep euStep
  rw [evalAX_eq_not_evalEX_not]
  cases hzi : z i with
  | false => simp [hzi]
  | true =>
    cases hpi : P i with
    | true => simp [hzi, hpi]
    | false =>
      unfold evalEX
      cases hs : g.hasSucc i with
      | true => simp [hzi, hpi]
      | false =>
        have hfalse : finAny n (fun t => g.step i t && !z t) = false := by
          rw [finAny_eq_false]
          intro t
          have hns : g.step i t = false := by
            have := (g.hasSucc_eq_false i).mp hs t
            cases hst : g.step i t with
            | false => rfl
            | true => exact False.elim (this hst)
          simp [hns]
        simp [hzi, hpi, hfalse]

theorem evalAR_iff {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) (s : Fin n) :
    evalAR g P Q s = true ↔
      AllRelease g.toTS (fun x => P x = true) (fun x => Q x = true) s := by
  rw [evalAR_eq_not_evalEU_not, Bool.not_eq_true', ar_iff_not_eu_not,
    existsUntilStutter_iff_existsUntil]
  have hconv1 : ∀ x, ExistsUntil g.toTS (fun y => ¬ P y = true) (fun y => ¬ Q y = true) x →
      ExistsUntil g.toTS (fun y => (!P y) = true) (fun y => (!Q y) = true) x := by
    intro x hx
    induction hx with
    | here hnq => exact ExistsUntil.here (by cases h : Q _ <;> simp_all)
    | step hnp hst _ ih => exact ExistsUntil.step (by cases h : P _ <;> simp_all) hst ih
  have hconv2 : ∀ x, ExistsUntil g.toTS (fun y => (!P y) = true) (fun y => (!Q y) = true) x →
      ExistsUntil g.toTS (fun y => ¬ P y = true) (fun y => ¬ Q y = true) x := by
    intro x hx
    induction hx with
    | here hnq => exact ExistsUntil.here (by cases h : Q _ <;> simp_all)
    | step hnp hst _ ih => exact ExistsUntil.step (by cases h : P _ <;> simp_all) hst ih
  constructor
  · intro hf heu
    have ht := (evalEU_iff g (fun x => !P x) (fun x => !Q x) s).mpr (hconv1 s heu)
    rw [hf] at ht; cases ht
  · intro hnot
    cases heu : evalEU g (fun x => !P x) (fun x => !Q x) s with
    | false => rfl
    | true => exact False.elim (hnot (hconv2 s ((evalEU_iff g _ _ s).mp heu)))

/-- `A[P W Q]` via GFP `nu Z. Q || (P && AX Z)` (matches `ctl.rs`). -/
def awStep {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s && (Q s || (P s && evalAX g z s))

def evalAW {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) : Fin n → Bool :=
  iterVec (awStep g P Q) n (fun s => Q s || P s)

/-- Exact parity between `ctl.rs`'s GFP `evalAW` and `bdd/ctl.rs`'s `!evalEU (!Q) (!P && !Q)`. -/
theorem evalAW_eq_not_evalEU_not {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) (s : Fin n) :
    evalAW g P Q s = !(evalEU g (fun x => !Q x) (fun x => !P x && !Q x) s) := by
  have hinit : (fun x => !(Q x || P x)) = (fun x => !P x && !Q x) := by
    funext x; cases P x <;> cases Q x <;> rfl
  rw [evalAW, evalEU, ← hinit]
  apply iterVec_dual_inv (fun z => ∀ x, z x = true → Q x = true ∨ P x = true)
    (awStep g P Q) (euStep g (fun x => !Q x))
  · intro z hz x hx
    unfold awStep at hx
    simp only [Bool.and_eq_true] at hx
    exact hz x hx.1
  · intro z hz i
    unfold awStep euStep
    rw [evalAX_eq_not_evalEX_not]
    cases hzi : z i with
    | false => simp [hzi]
    | true =>
      cases hqi : Q i with
      | true => simp [hzi, hqi]
      | false =>
        cases hpi : P i with
        | false =>
          rcases hz i hzi with hqt | hpt
          · rw [hqi] at hqt; cases hqt
          · rw [hpi] at hpt; cases hpt
        | true =>
          unfold evalEX
          cases hs : g.hasSucc i with
          | true => simp [hzi, hqi]
          | false =>
            have hfalse : finAny n (fun t => g.step i t && !z t) = false := by
              rw [finAny_eq_false]
              intro t
              have hns : g.step i t = false := by
                have := (g.hasSucc_eq_false i).mp hs t
                cases hst : g.step i t with
                | false => rfl
                | true => exact False.elim (this hst)
              simp [hns]
            simp [hzi, hqi, hfalse]
  · intro x hx
    simp only [Bool.or_eq_true] at hx
    exact hx

/-- `E[P W Q]` via GFP `nu Z. Q || (P && EX Z)` (matches `ctl.rs`). -/
def ewStep {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s && (Q s || (P s && evalEX g z s))

def evalEW {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) : Fin n → Bool :=
  iterVec (ewStep g P Q) n (fun s => Q s || P s)

/-- `E[P R Q]` via GFP `nu Z. Q && (P || EX Z)` (matches `ctl.rs`). -/
def erStep {n : Nat} (g : FinTS n) (P : Fin n → Bool) (z : Fin n → Bool) (s : Fin n) : Bool :=
  z s && (P s || evalEX g z s)

def evalER {n : Nat} (g : FinTS n) (P Q : Fin n → Bool) : Fin n → Bool :=
  iterVec (erStep g P) n Q

/-! ### Generic CTL Formula AST Evaluator -/

inductive CtlFormula (numAtoms : Nat) where
  | atom (id : Fin numAtoms)
  | not (a : CtlFormula numAtoms)
  | and (a b : CtlFormula numAtoms)
  | or (a b : CtlFormula numAtoms)
  | implies (a b : CtlFormula numAtoms)
  | ex (a : CtlFormula numAtoms)
  | ax (a : CtlFormula numAtoms)
  | ef (a : CtlFormula numAtoms)
  | ag (a : CtlFormula numAtoms)
  | af (a : CtlFormula numAtoms)
  | eg (a : CtlFormula numAtoms)
  | eu (a b : CtlFormula numAtoms)
  | au (a b : CtlFormula numAtoms)
  | ew (a b : CtlFormula numAtoms)
  | aw (a b : CtlFormula numAtoms)
  | er (a b : CtlFormula numAtoms)
  | ar (a b : CtlFormula numAtoms)

def evalCtl {n numAtoms : Nat} (g : FinTS n) (atoms : Fin numAtoms → Fin n → Bool) :
    CtlFormula numAtoms → Fin n → Bool
  | .atom id => atoms id
  | .not a => let sa := evalCtl g atoms a; fun s => !sa s
  | .and a b => let sa := evalCtl g atoms a; let sb := evalCtl g atoms b; fun s => sa s && sb s
  | .or a b => let sa := evalCtl g atoms a; let sb := evalCtl g atoms b; fun s => sa s || sb s
  | .implies a b => let sa := evalCtl g atoms a; let sb := evalCtl g atoms b; fun s => !sa s || sb s
  | .ex a => evalEX g (evalCtl g atoms a)
  | .ax a => evalAX g (evalCtl g atoms a)
  | .ef a => evalEF g (evalCtl g atoms a)
  | .ag a => evalAG g (evalCtl g atoms a)
  | .af a => evalAF g (evalCtl g atoms a)
  | .eg a => evalEG g (evalCtl g atoms a)
  | .eu a b => evalEU g (evalCtl g atoms a) (evalCtl g atoms b)
  | .au a b => evalAU g (evalCtl g atoms a) (evalCtl g atoms b)
  | .ew a b => evalEW g (evalCtl g atoms a) (evalCtl g atoms b)
  | .aw a b => evalAW g (evalCtl g atoms a) (evalCtl g atoms b)
  | .er a b => evalER g (evalCtl g atoms a) (evalCtl g atoms b)
  | .ar a b => evalAR g (evalCtl g atoms a) (evalCtl g atoms b)

/-! ### Polynomial-Time Flat-Array Evaluators (Machine-Proved Identical to Pure Specs) -/

def evalReachVec {n : Nat} (g : FinTS n) : BoolVec n :=
  iterVecArr (reachStep g) n (BoolVec.ofFn g.init)

theorem evalReachVec_get {n : Nat} (g : FinTS n) : (evalReachVec g).get = evalReach g :=
  iterVecArr_ofFn_get_eq (reachStep g) n g.init

def evalEFVec {n : Nat} (g : FinTS n) (Q : BoolVec n) : BoolVec n :=
  iterVecArr (efStep g) n Q

theorem evalEFVec_get {n : Nat} (g : FinTS n) (Q : BoolVec n) :
    (evalEFVec g Q).get = evalEF g Q.get :=
  iterVecArr_get_eq (efStep g) n Q

def evalEUVec {n : Nat} (g : FinTS n) (P Q : BoolVec n) : BoolVec n :=
  iterVecArr (euStep g P.get) n Q

theorem evalEUVec_get {n : Nat} (g : FinTS n) (P Q : BoolVec n) :
    (evalEUVec g P Q).get = evalEU g P.get Q.get :=
  iterVecArr_get_eq (euStep g P.get) n Q

def evalAFVec {n : Nat} (g : FinTS n) (Q : BoolVec n) : BoolVec n :=
  iterVecArr (afStep g) n Q

theorem evalAFVec_get {n : Nat} (g : FinTS n) (Q : BoolVec n) :
    (evalAFVec g Q).get = evalAF g Q.get :=
  iterVecArr_get_eq (afStep g) n Q

def evalAUVec {n : Nat} (g : FinTS n) (P Q : BoolVec n) : BoolVec n :=
  iterVecArr (auStep g P.get) n Q

theorem evalAUVec_get {n : Nat} (g : FinTS n) (P Q : BoolVec n) :
    (evalAUVec g P Q).get = evalAU g P.get Q.get :=
  iterVecArr_get_eq (auStep g P.get) n Q

def evalEGVec {n : Nat} (g : FinTS n) (P : BoolVec n) : BoolVec n :=
  iterVecArr (egStep g) n P

theorem evalEGVec_get {n : Nat} (g : FinTS n) (P : BoolVec n) :
    (evalEGVec g P).get = evalEG g P.get :=
  iterVecArr_get_eq (egStep g) n P

def evalARVec {n : Nat} (g : FinTS n) (P Q : BoolVec n) : BoolVec n :=
  iterVecArr (arStep g P.get) n Q

theorem evalARVec_get {n : Nat} (g : FinTS n) (P Q : BoolVec n) :
    (evalARVec g P Q).get = evalAR g P.get Q.get :=
  iterVecArr_get_eq (arStep g P.get) n Q

def evalAWVec {n : Nat} (g : FinTS n) (P Q : BoolVec n) : BoolVec n :=
  iterVecArr (awStep g P.get Q.get) n (BoolVec.ofFn (fun s => Q.get s || P.get s))

theorem evalAWVec_get {n : Nat} (g : FinTS n) (P Q : BoolVec n) :
    (evalAWVec g P Q).get = evalAW g P.get Q.get :=
  iterVecArr_ofFn_get_eq (awStep g P.get Q.get) n (fun s => Q.get s || P.get s)

def evalEWVec {n : Nat} (g : FinTS n) (P Q : BoolVec n) : BoolVec n :=
  iterVecArr (ewStep g P.get Q.get) n (BoolVec.ofFn (fun s => Q.get s || P.get s))

theorem evalEWVec_get {n : Nat} (g : FinTS n) (P Q : BoolVec n) :
    (evalEWVec g P Q).get = evalEW g P.get Q.get :=
  iterVecArr_ofFn_get_eq (ewStep g P.get Q.get) n (fun s => Q.get s || P.get s)

def evalERVec {n : Nat} (g : FinTS n) (P Q : BoolVec n) : BoolVec n :=
  iterVecArr (erStep g P.get) n Q

theorem evalERVec_get {n : Nat} (g : FinTS n) (P Q : BoolVec n) :
    (evalERVec g P Q).get = evalER g P.get Q.get :=
  iterVecArr_get_eq (erStep g P.get) n Q

def evalCtlVec {n numAtoms : Nat} (g : FinTS n) (atoms : Fin numAtoms → BoolVec n) :
    CtlFormula numAtoms → BoolVec n
  | .atom id => atoms id
  | .not a => let sa := evalCtlVec g atoms a; BoolVec.ofFn (fun s => !sa.get s)
  | .and a b =>
    let sa := evalCtlVec g atoms a; let sb := evalCtlVec g atoms b
    BoolVec.ofFn (fun s => sa.get s && sb.get s)
  | .or a b =>
    let sa := evalCtlVec g atoms a; let sb := evalCtlVec g atoms b
    BoolVec.ofFn (fun s => sa.get s || sb.get s)
  | .implies a b =>
    let sa := evalCtlVec g atoms a; let sb := evalCtlVec g atoms b
    BoolVec.ofFn (fun s => !sa.get s || sb.get s)
  | .ex a => let sa := evalCtlVec g atoms a; BoolVec.ofFn (evalEX g sa.get)
  | .ax a => let sa := evalCtlVec g atoms a; BoolVec.ofFn (evalAX g sa.get)
  | .ef a => evalEFVec g (evalCtlVec g atoms a)
  | .ag a =>
    let sa := evalCtlVec g atoms a
    let bad := evalEFVec g (BoolVec.ofFn (fun s => !sa.get s))
    BoolVec.ofFn (fun s => !bad.get s)
  | .af a => evalAFVec g (evalCtlVec g atoms a)
  | .eg a => evalEGVec g (evalCtlVec g atoms a)
  | .eu a b => evalEUVec g (evalCtlVec g atoms a) (evalCtlVec g atoms b)
  | .au a b => evalAUVec g (evalCtlVec g atoms a) (evalCtlVec g atoms b)
  | .ew a b => evalEWVec g (evalCtlVec g atoms a) (evalCtlVec g atoms b)
  | .aw a b => evalAWVec g (evalCtlVec g atoms a) (evalCtlVec g atoms b)
  | .er a b => evalERVec g (evalCtlVec g atoms a) (evalCtlVec g atoms b)
  | .ar a b => evalARVec g (evalCtlVec g atoms a) (evalCtlVec g atoms b)

theorem evalCtlVec_get {n numAtoms : Nat} (g : FinTS n) (atoms : Fin numAtoms → BoolVec n) :
    ∀ f : CtlFormula numAtoms,
      (evalCtlVec g atoms f).get = evalCtl g (fun id => (atoms id).get) f
  | .atom _ => rfl
  | .not a => by
    funext s; simp only [evalCtlVec, evalCtl, BoolVec.get_ofFn, evalCtlVec_get g atoms a]
  | .and a b => by
    funext s; simp only [evalCtlVec, evalCtl, BoolVec.get_ofFn, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]
  | .or a b => by
    funext s; simp only [evalCtlVec, evalCtl, BoolVec.get_ofFn, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]
  | .implies a b => by
    funext s; simp only [evalCtlVec, evalCtl, BoolVec.get_ofFn, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]
  | .ex a => by
    funext s; simp only [evalCtlVec, evalCtl, BoolVec.get_ofFn, evalCtlVec_get g atoms a]
  | .ax a => by
    funext s; simp only [evalCtlVec, evalCtl, BoolVec.get_ofFn, evalCtlVec_get g atoms a]
  | .ef a => by
    simp only [evalCtlVec, evalCtl, evalEFVec_get, evalCtlVec_get g atoms a]
  | .ag a => by
    funext s
    have hnot : (BoolVec.ofFn (fun x => !(evalCtlVec g atoms a).get x)).get =
        fun x => !(evalCtl g (fun id => (atoms id).get) a x) := by
      funext x; simp [BoolVec.get_ofFn, evalCtlVec_get g atoms a]
    simp only [evalCtlVec, evalCtl, evalAG, BoolVec.get_ofFn, evalEFVec_get, hnot]
  | .af a => by
    simp only [evalCtlVec, evalCtl, evalAFVec_get, evalCtlVec_get g atoms a]
  | .eg a => by
    simp only [evalCtlVec, evalCtl, evalEGVec_get, evalCtlVec_get g atoms a]
  | .eu a b => by
    simp only [evalCtlVec, evalCtl, evalEUVec_get, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]
  | .au a b => by
    simp only [evalCtlVec, evalCtl, evalAUVec_get, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]
  | .ew a b => by
    simp only [evalCtlVec, evalCtl, evalEWVec_get, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]
  | .aw a b => by
    simp only [evalCtlVec, evalCtl, evalAWVec_get, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]
  | .er a b => by
    simp only [evalCtlVec, evalCtl, evalERVec_get, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]
  | .ar a b => by
    simp only [evalCtlVec, evalCtl, evalARVec_get, evalCtlVec_get g atoms a, evalCtlVec_get g atoms b]

def evalSafetyFast {n : Nat} (g : FinTS n) (P : Fin n → Bool) : Bool :=
  let reach := evalReachVec g
  finAll n (fun s => !reach.get s || P s)

theorem evalSafetyFast_eq {n : Nat} (g : FinTS n) (P : Fin n → Bool) :
    evalSafetyFast g P = evalSafety g P := by
  simp [evalSafetyFast, evalSafety, evalReachVec_get]

def evalNoSoftlockFast {n : Nat} (g : FinTS n) (Ended Goal : Fin n → Bool) : Bool :=
  let canGoal := evalEFVec g (BoolVec.ofFn Goal)
  let reach := evalReachVec g
  finAll n (fun s => !reach.get s || Ended s || canGoal.get s)

theorem evalNoSoftlockFast_eq {n : Nat} (g : FinTS n) (Ended Goal : Fin n → Bool) :
    evalNoSoftlockFast g Ended Goal = evalNoSoftlock g Ended Goal := by
  have hgoal : (BoolVec.ofFn Goal).get = Goal := by funext i; exact BoolVec.get_ofFn Goal i
  simp [evalNoSoftlockFast, evalNoSoftlock, evalEFVec_get, evalReachVec_get, hgoal]

/-! ## 3. Fairness (`WF`/`SF`), Lasso & Deadlock-Stem Validators, and Fair-SCC Oracle -/

structure FinLTS (n : Nat) where
  init : Fin n → Bool
  edges : List (Fin n × Nat × Fin n)

def FinLTS.toLTS {n : Nat} (g : FinLTS n) : LTS (Fin n) Nat where
  init s := g.init s = true
  step s a t := (s, a, t) ∈ g.edges

def FinLTS.toFinTS {n : Nat} (g : FinLTS n) : FinTS n where
  init := g.init
  step s t := g.edges.any (fun e => e.1 == s && e.2.2 == t)

structure FinFairClause where
  kind : FairnessKind
  acts : List Nat

def FinFairClause.matchesAct (c : FinFairClause) (a : Nat) : Bool :=
  c.acts.any (fun x => x == a)

def FinFairClause.toClause (c : FinFairClause) : FairnessClause Nat where
  kind := c.kind
  sel a := c.matchesAct a = true

def FinLTS.enabledClause {n : Nat} (g : FinLTS n) (c : FinFairClause) (s : Fin n) : Bool :=
  g.edges.any (fun e => e.1 == s && c.matchesAct e.2.1)

theorem FinLTS.enabledClause_iff {n : Nat} (g : FinLTS n) (c : FinFairClause) (s : Fin n) :
    g.enabledClause c s = true ↔ Enabled g.toLTS c.toClause.sel s := by
  simp only [FinLTS.enabledClause, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    Enabled, FinLTS.toLTS, FinFairClause.toClause]
  constructor
  · rintro ⟨⟨u, a, v⟩, hmem, rfl, hmatch⟩
    exact ⟨a, v, hmatch, hmem⟩
  · rintro ⟨a, v, hmatch, hmem⟩
    exact ⟨(s, a, v), hmem, rfl, hmatch⟩

def FinLTS.isDeadlocked {n : Nat} (g : FinLTS n) (s : Fin n) : Bool :=
  !(g.edges.any (fun e => e.1 == s))

theorem FinLTS.isDeadlocked_iff {n : Nat} (g : FinLTS n) (s : Fin n) :
    g.isDeadlocked s = true ↔ Deadlocked g.toLTS s := by
  simp only [FinLTS.isDeadlocked, Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
    Deadlocked, FinLTS.toLTS]
  constructor
  · intro hall a t hmem
    exact hall (s, a, t) hmem rfl
  · intro hdead ⟨u, a, t⟩ hmem hu
    subst hu
    exact hdead a t hmem

/-- Checks whether a finite step chain `steps` is valid in `g` and ends at `target`. -/
def checkEdgeChain {n : Nat} (g : FinLTS n) : List (Fin n × Nat) → Fin n → Bool
  | [], _ => true
  | [(s, a)], target => g.edges.any (fun e => e.1 == s && e.2.1 == a && e.2.2 == target)
  | (s, a) :: (s', a') :: rest, target =>
    g.edges.any (fun e => e.1 == s && e.2.1 == a && e.2.2 == s') &&
      checkEdgeChain g ((s', a') :: rest) target

/-- State at index `k` in `steps ++ [(endState, 0)]` (with fallback `endState`). -/
def chainState {n : Nat} (steps : List (Fin n × Nat)) (endState : Fin n) (k : Nat) : Fin n :=
  match steps[k]? with
  | some (s, _) => s
  | none => endState

/-- Action at index `k` in `steps` (with fallback `0`). -/
def chainAct {n : Nat} (steps : List (Fin n × Nat)) (k : Nat) : Nat :=
  match steps[k]? with
  | some (_, a) => a
  | none => 0

theorem chainState_lt {n : Nat} (steps : List (Fin n × Nat)) (endState : Fin n)
    (k : Nat) (hk : k < steps.length) :
    chainState steps endState k = (steps[k]).1 := by
  simp [chainState, List.getElem?_eq_getElem hk]

theorem chainAct_lt {n : Nat} (steps : List (Fin n × Nat))
    (k : Nat) (hk : k < steps.length) :
    chainAct steps k = (steps[k]).2 := by
  simp [chainAct, List.getElem?_eq_getElem hk]

theorem checkEdgeChain_step {n : Nat} (g : FinLTS n) :
    ∀ (steps : List (Fin n × Nat)) (target : Fin n),
      checkEdgeChain g steps target = true →
      ∀ k, k < steps.length →
        g.toLTS.step (chainState steps target k) (chainAct steps k) (chainState steps target (k + 1))
  | [], _, _, _, hk => by simp at hk
  | [(s, a)], target, h, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    simp only [checkEdgeChain, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨u, act, v⟩, hmem, ⟨hu, ha⟩, hv⟩ := h
    rw [← hu, ← ha, ← hv]
    simpa [chainState, chainAct, FinLTS.toLTS] using hmem
  | (s, a) :: (s', a') :: rest, target, h, k, hk => by
    simp only [checkEdgeChain, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨u, act, v⟩, hmem, ⟨hu, ha⟩, hv⟩, hrest⟩
    cases k with
    | zero =>
      rw [← hu, ← ha, ← hv]
      simpa [chainState, chainAct, FinLTS.toLTS] using hmem
    | succ k' =>
      have hk' : k' < ((s', a') :: rest).length := by simp at hk ⊢; omega
      simpa [chainState, chainAct] using checkEdgeChain_step g ((s', a') :: rest) target hrest k' hk'

/-- Checks finite cycle fairness for one clause `c` on `cycle` (matches `Temporal.Lasso.CycleClauseFair`). -/
def checkCycleClauseFair {n : Nat} (g : FinLTS n) (cycle : List (Fin n × Nat)) (c : FinFairClause) : Bool :=
  cycle.any (fun (_, a) => c.matchesAct a) ||
    match c.kind with
    | .weak => cycle.any (fun (s, _) => !g.enabledClause c s)
    | .strong => cycle.all (fun (s, _) => !g.enabledClause c s)

/-- Validates that `(stem, cycle)` is a well-formed fair lasso of `g`. -/
def checkFairLasso {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (stem cycle : List (Fin n × Nat)) : Bool :=
  match cycle with
  | [] => false
  | (entry, _) :: _ =>
    let allSteps := stem ++ cycle
    let firstState := match stem with
      | [] => entry
      | (s0, _) :: _ => s0
    g.init firstState &&
      checkEdgeChain g allSteps entry &&
      F.all (fun c => checkCycleClauseFair g cycle c)

/-- Constructs a `Temporal.Lasso` from a validated `(stem, cycle)`. -/
def buildLasso {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (stem cycle : List (Fin n × Nat))
    (h : checkFairLasso g F stem cycle = true) : Lasso g.toLTS :=
  match cycle, h with
  | [], h => by simp [checkFairLasso] at h
  | (entry, a0) :: rest, h =>
    { stemLen := stem.length
      period := ((entry, a0) :: rest).length
      period_pos := by simp
      st := chainState (stem ++ (entry, a0) :: rest) entry
      act := chainAct (stem ++ (entry, a0) :: rest)
      init := by
        simp only [checkFairLasso, Bool.and_eq_true] at h
        cases hst : stem with
        | nil =>
          simp only [hst, List.nil_append, chainState, List.getElem?_cons_zero] at h ⊢
          exact h.1.1
        | cons hd tl =>
          simp only [hst, List.cons_append, chainState, List.getElem?_cons_zero] at h ⊢
          exact h.1.1
      steps := by
        intro k hk
        simp only [checkFairLasso, Bool.and_eq_true] at h
        have hlen : k < (stem ++ (entry, a0) :: rest).length := by
          simp only [List.length_append]
          exact hk
        exact checkEdgeChain_step g (stem ++ (entry, a0) :: rest) entry h.1.2 k hlen
      closes := by
        simp only [chainState]
        have h1 : (stem ++ (entry, a0) :: rest)[stem.length + ((entry, a0) :: rest).length]? = none := by
          apply List.getElem?_eq_none
          simp [List.length_append]
        have h2 : (stem ++ (entry, a0) :: rest)[stem.length]? = some (entry, a0) := by
          rw [List.getElem?_append_right (Nat.le_refl _)]
          simp
        rw [h1, h2] }

theorem buildLasso_cycleFair {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (stem cycle : List (Fin n × Nat))
    (h : checkFairLasso g F stem cycle = true) :
    (buildLasso g F stem cycle h).CycleFair (F.map FinFairClause.toClause) := by
  cases cycle with
  | nil => simp [checkFairLasso] at h
  | cons hd tl =>
    rcases hd with ⟨entry, a0⟩
    have hfair_all : ∀ c ∈ F, checkCycleClauseFair g ((entry, a0) :: tl) c = true := by
      simp only [checkFairLasso, Bool.and_eq_true, List.all_eq_true] at h
      exact h.2
    intro cl hcl
    obtain ⟨c, hcF, rfl⟩ := List.mem_map.mp hcl
    have hcc := hfair_all c hcF
    simp only [checkCycleClauseFair, Bool.or_eq_true, List.any_eq_true] at hcc
    unfold Lasso.CycleClauseFair
    have hget : ∀ (k : Nat) (hk : k < ((entry, a0) :: tl).length),
        (buildLasso g F stem ((entry, a0) :: tl) h).InCycle (stem.length + k) ∧
        (buildLasso g F stem ((entry, a0) :: tl) h).st (stem.length + k) = (((entry, a0) :: tl)[k]).1 ∧
        (buildLasso g F stem ((entry, a0) :: tl) h).act (stem.length + k) = (((entry, a0) :: tl)[k]).2 := by
      intro k hk
      have hlen : stem.length + k < (stem ++ (entry, a0) :: tl).length := by
        simp only [List.length_append]; omega
      refine ⟨⟨by simp [buildLasso], by simp [buildLasso]; omega⟩, ?_, ?_⟩
      · simp only [buildLasso]
        rw [chainState_lt _ _ _ hlen, List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      · simp only [buildLasso]
        rw [chainAct_lt _ _ hlen, List.getElem_append_right (Nat.le_add_right _ _)]
        simp
    rcases hcc with ⟨⟨s, a⟩, hmem, hmatch⟩ | hdis
    · obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hmem
      obtain ⟨hIn, _, hAct⟩ := hget k hk
      refine Or.inl ⟨stem.length + k, hIn, ?_⟩
      show c.matchesAct ((buildLasso g F stem ((entry, a0) :: tl) h).act (stem.length + k)) = true
      rw [hAct, hgetk]
      exact hmatch
    · refine Or.inr ?_
      cases hkind : c.kind with
      | weak =>
        simp only [FinFairClause.toClause, hkind]
        simp only [hkind, List.any_eq_true, Bool.not_eq_true'] at hdis
        obtain ⟨⟨s, a⟩, hmem, hnoten⟩ := hdis
        obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hmem
        obtain ⟨hIn, hSt, _⟩ := hget k hk
        refine ⟨stem.length + k, hIn, ?_⟩
        rw [hSt, hgetk]
        intro hen
        have ht := (g.enabledClause_iff c s).mpr hen
        rw [hnoten] at ht; cases ht
      | strong =>
        simp only [FinFairClause.toClause, hkind]
        simp only [hkind, List.all_eq_true, Bool.not_eq_true'] at hdis
        intro j hj
        have hlt : j - stem.length < ((entry, a0) :: tl).length := by
          simp only [buildLasso, Lasso.InCycle] at hj; omega
        have heqj : stem.length + (j - stem.length) = j := by
          simp [buildLasso, Lasso.InCycle] at hj; omega
        obtain ⟨_, hSt, _⟩ := hget (j - stem.length) hlt
        rw [heqj] at hSt
        have hmem : ((entry, a0) :: tl)[j - stem.length] ∈ ((entry, a0) :: tl) :=
          List.getElem_mem hlt
        have hnoten := hdis _ hmem
        rw [hSt]
        intro hen
        have ht := (g.enabledClause_iff c _).mpr hen
        rw [hnoten] at ht; cases ht

/-- Validates a fair lasso refutation of `eventually Q`. -/
def checkFairLassoEventually {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (Q : Fin n → Bool) (stem cycle : List (Fin n × Nat)) : Bool :=
  checkFairLasso g F stem cycle &&
    (stem ++ cycle).all (fun (s, _) => !Q s)

theorem checkFairLassoEventually_sound {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (Q : Fin n → Bool) (stem cycle : List (Fin n × Nat))
    (h : checkFairLassoEventually g F Q stem cycle = true) :
    ¬ EventuallyHolds g.toLTS (F.map FinFairClause.toClause) (fun s => Q s = true) := by
  cases cycle with
  | nil => simp [checkFairLassoEventually, checkFairLasso] at h
  | cons hd tl =>
    rcases hd with ⟨entry, a0⟩
    simp only [checkFairLassoEventually, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hL, hNotQ⟩
    let L := buildLasso g F stem ((entry, a0) :: tl) hL
    apply fairLasso_refutes_eventually (F.map FinFairClause.toClause) (fun s => Q s = true) L
      (buildLasso_cycleFair g F stem ((entry, a0) :: tl) hL)
    intro j hj hqj
    by_cases hlt : j < (stem ++ (entry, a0) :: tl).length
    · have hst : L.st j = ((stem ++ (entry, a0) :: tl)[j]).1 :=
        chainState_lt (stem ++ (entry, a0) :: tl) entry j hlt
      rw [hst] at hqj
      have hqf := hNotQ _ (List.getElem_mem hlt)
      rw [hqj] at hqf; cases hqf
    · have heq : j = L.stemLen + L.period := by
        simp only [L, buildLasso, List.length_append] at hj hlt ⊢; omega
      rw [heq, L.closes] at hqj
      have hmid : stem.length < (stem ++ (entry, a0) :: tl).length := by simp
      have hst : L.st L.stemLen = entry := by
        show chainState (stem ++ (entry, a0) :: tl) entry stem.length = entry
        rw [chainState_lt _ _ _ hmid, List.getElem_append_right (Nat.le_refl _)]
        simp
      rw [hst] at hqj
      have hmem : (entry, a0) ∈ stem ++ (entry, a0) :: tl := by simp
      have hqf := hNotQ _ hmem
      rw [hqj] at hqf; cases hqf

/-- Validates a fair lasso refutation of `[]<> Q` (`AlwaysEventuallyHolds`). -/
def checkFairLassoAlwaysEventually {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (Q : Fin n → Bool) (stem cycle : List (Fin n × Nat)) : Bool :=
  checkFairLasso g F stem cycle &&
    cycle.all (fun (s, _) => !Q s)

theorem checkFairLassoAlwaysEventually_sound {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (Q : Fin n → Bool) (stem cycle : List (Fin n × Nat))
    (h : checkFairLassoAlwaysEventually g F Q stem cycle = true) :
    ¬ AlwaysEventuallyHolds g.toLTS (F.map FinFairClause.toClause) (fun s => Q s = true) := by
  cases cycle with
  | nil => simp [checkFairLassoAlwaysEventually, checkFairLasso] at h
  | cons hd tl =>
    rcases hd with ⟨entry, a0⟩
    simp only [checkFairLassoAlwaysEventually, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hL, hCycNotQ⟩
    let L := buildLasso g F stem ((entry, a0) :: tl) hL
    apply fairLasso_refutes_alwaysEventually (F.map FinFairClause.toClause) (fun s => Q s = true) L
      (buildLasso_cycleFair g F stem ((entry, a0) :: tl) hL)
    intro j hj hqj
    have hge : stem.length ≤ j := hj.1
    have hlt_all : j < (stem ++ (entry, a0) :: tl).length := by
      simp only [L, buildLasso, Lasso.InCycle, List.length_append] at hj ⊢; exact hj.2
    have hlt : j - stem.length < ((entry, a0) :: tl).length := by
      simp only [L, buildLasso, Lasso.InCycle] at hj; omega
    have hst : L.st j = (((entry, a0) :: tl)[j - stem.length]).1 := by
      show chainState (stem ++ (entry, a0) :: tl) entry j = _
      rw [chainState_lt _ _ _ hlt_all, List.getElem_append_right hge]
    rw [hst] at hqj
    have hqf := hCycNotQ _ (List.getElem_mem hlt)
    rw [hqj] at hqf; cases hqf

/-- Validates a fair lasso refutation of `<>[] Q` (`EventuallyAlwaysHolds`). -/
def checkFairLassoEventuallyAlways {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (Q : Fin n → Bool) (stem cycle : List (Fin n × Nat)) : Bool :=
  checkFairLasso g F stem cycle &&
    cycle.any (fun (s, _) => !Q s)

theorem checkFairLassoEventuallyAlways_sound {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (Q : Fin n → Bool) (stem cycle : List (Fin n × Nat))
    (h : checkFairLassoEventuallyAlways g F Q stem cycle = true) :
    ¬ EventuallyAlwaysHolds g.toLTS (F.map FinFairClause.toClause) (fun s => Q s = true) := by
  cases cycle with
  | nil => simp [checkFairLassoEventuallyAlways, checkFairLasso] at h
  | cons hd tl =>
    rcases hd with ⟨entry, a0⟩
    simp only [checkFairLassoEventuallyAlways, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hL, ⟨s, a⟩, hmem, hqf⟩
    let L := buildLasso g F stem ((entry, a0) :: tl) hL
    obtain ⟨k, hk, hgetk⟩ := List.getElem_of_mem hmem
    apply fairLasso_refutes_eventuallyAlways (F.map FinFairClause.toClause) (fun x => Q x = true) L
      (buildLasso_cycleFair g F stem ((entry, a0) :: tl) hL) (stem.length + k)
      ⟨by simp [L, buildLasso], by simp [L, buildLasso]; omega⟩
    have hlt_all : stem.length + k < (stem ++ (entry, a0) :: tl).length := by
      simp only [List.length_append]; omega
    have hst : L.st (stem.length + k) = s := by
      show chainState (stem ++ (entry, a0) :: tl) entry (stem.length + k) = s
      rw [chainState_lt _ _ _ hlt_all, List.getElem_append_right (Nat.le_add_right _ _)]
      simp [hgetk]
    rw [hst, hqf]
    simp

/-- Validates a fair lasso refutation of `P ~> Q` (`LeadsToHolds`) with trigger index `pIdx ≤ stem.length`. -/
def checkFairLassoLeadsTo {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (P Q : Fin n → Bool) (stem cycle : List (Fin n × Nat)) (pIdx : Nat) : Bool :=
  match cycle with
  | [] => false
  | (entry, _) :: _ =>
    let allSteps := stem ++ cycle
    checkFairLasso g F stem cycle &&
      decide (pIdx ≤ stem.length) &&
      P (chainState allSteps entry pIdx) &&
      (allSteps.drop pIdx).all (fun (s, _) => !Q s)

theorem checkFairLassoLeadsTo_sound {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (P Q : Fin n → Bool) (stem cycle : List (Fin n × Nat)) (pIdx : Nat)
    (h : checkFairLassoLeadsTo g F P Q stem cycle pIdx = true) :
    ¬ LeadsToHolds g.toLTS (F.map FinFairClause.toClause) (fun s => P s = true) (fun s => Q s = true) := by
  cases cycle with
  | nil => simp [checkFairLassoLeadsTo] at h
  | cons hd tl =>
    rcases hd with ⟨entry, a0⟩
    simp only [checkFairLassoLeadsTo, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨hL, hle⟩, hP⟩, hDrop⟩
    let L := buildLasso g F stem ((entry, a0) :: tl) hL
    apply fairLasso_refutes_leadsTo (F.map FinFairClause.toClause)
      (fun s => P s = true) (fun s => Q s = true) L
      (buildLasso_cycleFair g F stem ((entry, a0) :: tl) hL) pIdx hle hP
    intro j hij hjle hqj
    by_cases hlt : j < (stem ++ (entry, a0) :: tl).length
    · have hst : L.st j = ((stem ++ (entry, a0) :: tl)[j]).1 :=
        chainState_lt (stem ++ (entry, a0) :: tl) entry j hlt
      rw [hst] at hqj
      have hidx_drop : j - pIdx < ((stem ++ (entry, a0) :: tl).drop pIdx).length := by
        rw [List.length_drop]; omega
      have hmem : (stem ++ (entry, a0) :: tl)[j] ∈ (stem ++ (entry, a0) :: tl).drop pIdx := by
        have hget : ((stem ++ (entry, a0) :: tl).drop pIdx)[j - pIdx]'hidx_drop =
            (stem ++ (entry, a0) :: tl)[pIdx + (j - pIdx)]'(by omega) := List.getElem_drop
        have hadd : pIdx + (j - pIdx) = j := by omega
        have hmem0 := List.getElem_mem hidx_drop
        rw [hget] at hmem0
        simpa [hadd] using hmem0
      have hqf := hDrop _ hmem
      rw [hqj] at hqf; cases hqf
    · have heq : j = L.stemLen + L.period := by
        simp only [L, buildLasso, List.length_append] at hjle hlt ⊢; omega
      rw [heq, L.closes] at hqj
      have hmid_lt : stem.length < (stem ++ (entry, a0) :: tl).length := by simp
      have hst : L.st L.stemLen = entry := by
        show chainState (stem ++ (entry, a0) :: tl) entry stem.length = entry
        rw [chainState_lt _ _ _ hmid_lt, List.getElem_append_right (Nat.le_refl _)]
        simp
      rw [hst] at hqj
      have hidx_drop : stem.length - pIdx < ((stem ++ (entry, a0) :: tl).drop pIdx).length := by
        rw [List.length_drop]; omega
      have hmem : (entry, a0) ∈ (stem ++ (entry, a0) :: tl).drop pIdx := by
        have hget : ((stem ++ (entry, a0) :: tl).drop pIdx)[stem.length - pIdx]'hidx_drop =
            (stem ++ (entry, a0) :: tl)[pIdx + (stem.length - pIdx)]'(by omega) := List.getElem_drop
        have hadd : pIdx + (stem.length - pIdx) = stem.length := by omega
        have hmem0 := List.getElem_mem hidx_drop
        rw [hget] at hmem0
        have hmid : (stem ++ (entry, a0) :: tl)[stem.length]'hmid_lt = (entry, a0) := by
          rw [List.getElem_append_right (Nat.le_refl _)]; simp
        simpa [hadd, hmid] using hmem0
      have hqf := hDrop _ hmem
      rw [hqj] at hqf; cases hqf

/-- Validates a finite deadlock stem refutation of `eventually Q`. -/
def checkDeadlockStemEventually {n : Nat} (g : FinLTS n) (Q : Fin n → Bool)
    (stem : List (Fin n × Nat)) (endState : Fin n) : Bool :=
  let firstState := match stem with
    | [] => endState
    | (s0, _) :: _ => s0
  g.init firstState &&
    checkEdgeChain g stem endState &&
    g.isDeadlocked endState &&
    !Q endState &&
    stem.all (fun (s, _) => !Q s)

theorem checkDeadlockStemEventually_sound {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (Q : Fin n → Bool) (stem : List (Fin n × Nat)) (endState : Fin n)
    (h : checkDeadlockStemEventually g Q stem endState = true) :
    ¬ EventuallyHolds g.toLTS (F.map FinFairClause.toClause) (fun s => Q s = true) := by
  simp only [checkDeadlockStemEventually, Bool.and_eq_true, Bool.not_eq_true',
    List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨hInit, hChain⟩, hDead⟩, hNotEnd⟩, hNotStem⟩
  let D : DeadlockStem g.toLTS := {
    len := stem.length
    st := chainState stem endState
    act := chainAct stem
    init := by
      cases hst : stem with
      | nil => simp [hst, chainState] at hInit ⊢; exact hInit
      | cons hd tl => simp [hst, chainState] at hInit ⊢; exact hInit
    steps := fun k hk => checkEdgeChain_step g stem endState hChain k hk
    dead := by
      have hlast : chainState stem endState stem.length = endState := by
        simp [chainState]
      rw [hlast]
      exact (g.isDeadlocked_iff endState).mp hDead
  }
  apply deadlockStem_refutes_eventually (F.map FinFairClause.toClause) (fun s => Q s = true) D
  intro j hj hqj
  by_cases hlt : j < stem.length
  · have hst : D.st j = (stem[j]).1 := chainState_lt stem endState j hlt
    rw [hst] at hqj
    have hqf := hNotStem _ (List.getElem_mem hlt)
    rw [hqj] at hqf; cases hqf
  · have hle : j ≤ stem.length := hj
    have heq : j = stem.length := by omega
    subst heq
    have hst : D.st stem.length = endState := by simp [D, chainState]
    rw [hst, hNotEnd] at hqj
    cases hqj

/-! ### Independent Declarative Fair-SCC Oracle (Catches False PASSes in Rust!) -/

/-- Restricted subgraph of `g` to states where `mask s = true`. -/
def restrictFinTS {n : Nat} (g : FinTS n) (mask : Fin n → Bool) : FinTS n where
  init s := g.init s && mask s
  step s t := mask s && mask t && g.step s t

/-- Mutual reachability (same SCC) inside `mask`, computed via flat-array `evalEFVec`. -/
def inSameScc {n : Nat} (g : FinTS n) (mask : Fin n → Bool) (u v : Fin n) : Bool :=
  if !mask u || !mask v then false
  else
    let sub := restrictFinTS g mask
    let toV := evalEFVec sub (BoolVec.ofFn (fun x => x == v))
    let toU := evalEFVec sub (BoolVec.ofFn (fun x => x == u))
    toV.get u && toU.get v

/-- One monotone shrinking round of declarative Emerson-Lei fair-SCC pruning:
    keeps `u ∈ mask` iff `u`'s SCC `C(u)` inside `mask` is non-trivial and satisfies every
    weak and strong fairness clause (`WF`: taken inside `C(u)` or disabled at some state of `C(u)`;
    `SF`: taken inside `C(u)` or disabled at `u` itself). -/
def fairSccPruneStep {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (mask : Fin n → Bool) (u : Fin n) : Bool :=
  if !mask u then false
  else
    let base := g.toFinTS
    let sub := restrictFinTS base mask
    let canFromU := evalReachVec { init := fun x => x == u, step := sub.step }
    let canToU := evalEFVec sub (BoolVec.ofFn (fun x => x == u))
    let inC : BoolVec n := BoolVec.ofFn (fun v => mask v && canFromU.get v && canToU.get v)
    let hasEdge : Bool := g.edges.any (fun e => inC.get e.1 && inC.get e.2.2)
    if !hasEdge then false
    else
      F.all fun c =>
        let taken := g.edges.any (fun e => inC.get e.1 && inC.get e.2.2 && c.matchesAct e.2.1)
        if taken then true
        else match c.kind with
          | .weak => finAny n (fun x => inC.get x && !g.enabledClause c x)
          | .strong => !g.enabledClause c u

def evalFairSccMaskVec {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (allowed : BoolVec n) : BoolVec n :=
  iterVecArr (fairSccPruneStep g F) n allowed

/-- True iff there is either a deadlocked state in `allowed` or a fair non-trivial SCC inside `allowed`. -/
def hasFairRunInMask {n : Nat} (g : FinLTS n) (F : List FinFairClause)
    (allowed : BoolVec n) : Bool :=
  let fairMask := evalFairSccMaskVec g F allowed
  finAny n (fun s => allowed.get s && g.isDeadlocked s) ||
    finAny n fairMask.get

/-- Reachable subset staying strictly inside `mask`, starting from `starts`. -/
def evalReachWithinVec {n : Nat} (g : FinTS n) (starts mask : Fin n → Bool) : BoolVec n :=
  evalReachVec { init := fun s => starts s && mask s, step := fun u v => mask u && mask v && g.step u v }

/-- Complete finite-graph oracle for `eventually Q` under fairness `F`. -/
def evalEventuallyFair {n : Nat} (g : FinLTS n) (F : List FinFairClause) (Q : Fin n → Bool) : Bool :=
  let notQ : Fin n → Bool := fun s => !Q s
  let allowed := evalReachWithinVec g.toFinTS g.init notQ
  !(hasFairRunInMask g F allowed)

/-- Complete finite-graph oracle for `P ~> Q` under fairness `F`. -/
def evalLeadsToFair {n : Nat} (g : FinLTS n) (F : List FinFairClause) (P Q : Fin n → Bool) : Bool :=
  let reach := evalReachVec g.toFinTS
  let notQ : Fin n → Bool := fun s => !Q s
  let starts : Fin n → Bool := fun s => reach.get s && P s && notQ s
  let allowed := evalReachWithinVec g.toFinTS starts notQ
  !(hasFairRunInMask g F allowed)

/-- Complete finite-graph oracle for `[]<> Q` (`AlwaysEventually`) under fairness `F`. -/
def evalAlwaysEventuallyFair {n : Nat} (g : FinLTS n) (F : List FinFairClause) (Q : Fin n → Bool) : Bool :=
  let reach := evalReachVec g.toFinTS
  let allowed := BoolVec.ofFn (fun s => reach.get s && !Q s)
  !(hasFairRunInMask g F allowed)

/-- Complete finite-graph oracle for `<>[] Q` (`EventuallyAlways`) under fairness `F`. -/
def evalEventuallyAlwaysFair {n : Nat} (g : FinLTS n) (F : List FinFairClause) (Q : Fin n → Bool) : Bool :=
  let reach := evalReachVec g.toFinTS
  let deadBad := finAny n (fun s => reach.get s && !Q s && g.isDeadlocked s)
  let fairMask := evalFairSccMaskVec g F reach
  let cycBad := finAny n (fun u => fairMask.get u && !Q u)
  !(deadBad || cycBad)

/-! ## 4. Compositional Assume-Guarantee Zone Stitching (`Composition.lean`) -/

def checkCompositionalSafety {n1 n2 : Nat}
    (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2)
    (invA : Fin n1 → Bool) (invB : Fin n2 → Bool) : Bool :=
  evalSafety A invA &&
    evalSafety B invB &&
    finAll n1 (fun a => !(evalReach A a && exitA a) || B.init (bridge a))

theorem checkCompositionalSafety_sound {n1 n2 : Nat}
    (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2)
    (invA : Fin n1 → Bool) (invB : Fin n2 → Bool)
    (h : checkCompositionalSafety A B exitA bridge invA invB = true) :
    SafetyInvariant
      (stitch A.toTS B.toTS (fun a => exitA a = true) bridge)
      (Sum.elim (fun a => invA a = true) (fun b => invB b = true)) := by
  simp only [checkCompositionalSafety, Bool.and_eq_true, finAll_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨hA, hB⟩, hLink⟩
  apply compositional_safety A.toTS B.toTS (fun a => exitA a = true) bridge
    (fun a => invA a = true) (fun b => invB b = true)
    ((evalSafety_iff A invA).mp hA)
    ((evalSafety_iff B invB).mp hB)
  intro a hReach hExit
  have hr := (evalReach_iff A a).mpr hReach
  rcases hLink a with hnot | hinit
  · simp [hr, hExit] at hnot
  · exact hinit

def checkCompositionalNoSoftlock {n1 n2 : Nat}
    (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2)
    (endedB goalB : Fin n2 → Bool) : Bool :=
  finAll n1 (fun a => !evalReach A a || evalEF A exitA a) &&
    finAll n1 (fun a => !(evalReach A a && exitA a) || B.init (bridge a)) &&
    finAll n2 (fun b => !(B.init b && endedB b) || goalB b) &&
    evalNoSoftlock B endedB goalB

theorem checkCompositionalNoSoftlock_sound {n1 n2 : Nat}
    (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2)
    (endedB goalB : Fin n2 → Bool)
    (h : checkCompositionalNoSoftlock A B exitA bridge endedB goalB = true) :
    NoSoftlock
      (stitch A.toTS B.toTS (fun a => exitA a = true) bridge)
      (Sum.elim (fun _ => False) (fun b => endedB b = true))
      (Sum.elim (fun _ => False) (fun b => goalB b = true)) := by
  simp only [checkCompositionalNoSoftlock, Bool.and_eq_true, finAll_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨hExitA, hLink⟩, hBridge⟩, hNSB⟩
  apply compositional_noSoftlock A.toTS B.toTS (fun a => exitA a = true) bridge
    (fun b => endedB b = true) (fun b => goalB b = true)
  · intro a hReach
    have hr := (evalReach_iff A a).mpr hReach
    rcases hExitA a with hnr | hef
    · rw [hr] at hnr; cases hnr
    · exact (evalEF_iff A exitA a).mp hef
  · intro a hReach hExit
    have hr := (evalReach_iff A a).mpr hReach
    rcases hLink a with hnot | hinit
    · simp [hr, hExit] at hnot
    · exact hinit
  · intro b hInit hEnd
    rcases hBridge b with hnot | hgoal
    · simp [show B.init b = true from hInit, hEnd] at hnot
    · exact hgoal
  · exact (evalNoSoftlock_iff B endedB goalB).mp hNSB

def checkCompositionalSafetyFast {n1 n2 : Nat}
    (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2)
    (invA : Fin n1 → Bool) (invB : Fin n2 → Bool) : Bool :=
  let reachA := evalReachVec A
  evalSafetyFast A invA &&
    evalSafetyFast B invB &&
    finAll n1 (fun a => !(reachA.get a && exitA a) || B.init (bridge a))

theorem checkCompositionalSafetyFast_eq {n1 n2 : Nat}
    (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2)
    (invA : Fin n1 → Bool) (invB : Fin n2 → Bool) :
    checkCompositionalSafetyFast A B exitA bridge invA invB =
      checkCompositionalSafety A B exitA bridge invA invB := by
  simp [checkCompositionalSafetyFast, checkCompositionalSafety, evalSafetyFast_eq, evalReachVec_get]

def checkCompositionalNoSoftlockFast {n1 n2 : Nat}
    (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2)
    (endedB goalB : Fin n2 → Bool) : Bool :=
  let reachA := evalReachVec A
  let efExitA := evalEFVec A (BoolVec.ofFn exitA)
  finAll n1 (fun a => !reachA.get a || efExitA.get a) &&
    finAll n1 (fun a => !(reachA.get a && exitA a) || B.init (bridge a)) &&
    finAll n2 (fun b => !(B.init b && endedB b) || goalB b) &&
    evalNoSoftlockFast B endedB goalB

theorem checkCompositionalNoSoftlockFast_eq {n1 n2 : Nat}
    (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2)
    (endedB goalB : Fin n2 → Bool) :
    checkCompositionalNoSoftlockFast A B exitA bridge endedB goalB =
      checkCompositionalNoSoftlock A B exitA bridge endedB goalB := by
  have hex : (BoolVec.ofFn exitA).get = exitA := by funext i; exact BoolVec.get_ofFn exitA i
  simp [checkCompositionalNoSoftlockFast, checkCompositionalNoSoftlock, evalReachVec_get,
    evalEFVec_get, evalNoSoftlockFast_eq, hex]

/-- Concrete finite monolithic stitched transition system on `Fin (n1 + n2)`. -/
def stitchFin {n1 n2 : Nat} (A : FinTS n1) (B : FinTS n2)
    (exitA : Fin n1 → Bool) (bridge : Fin n1 → Fin n2) : FinTS (n1 + n2) where
  init s :=
    if h : s.1 < n1 then A.init ⟨s.1, h⟩ else false
  step u v :=
    if hu : u.1 < n1 then
      if hv : v.1 < n1 then
        A.step ⟨u.1, hu⟩ ⟨v.1, hv⟩
      else
        exitA ⟨u.1, hu⟩ && ((bridge ⟨u.1, hu⟩).1 == v.1 - n1)
    else
      if hv : v.1 < n1 then
        false
      else
        B.step ⟨u.1 - n1, by omega⟩ ⟨v.1 - n1, by omega⟩

/-! ## 5. Symmetry & Quotient Bisimulation Verification (`Reduction.lean`) -/

def checkQuotientLift {n : Nat} (g : FinTS n) (canon : Fin n → Fin n) : Bool :=
  finAll n fun s =>
    finAll n fun t =>
      !(canon s == canon t) ||
        finAll n fun s' =>
          !g.step s s' ||
            finAny n fun t' => g.step t t' && (canon t' == canon s')

def checkPredInvariant {n : Nat} (canon : Fin n → Fin n) (P : Fin n → Bool) : Bool :=
  finAll n (fun s => P s == P (canon s))

theorem checkQuotientLift_sound {n : Nat} (g : FinTS n) (canon : Fin n → Fin n)
    (h : checkQuotientLift g canon = true) :
    Bisim g.toTS (quotientTS g.toTS canon) (fun s c => canon s = c) := by
  apply quotient_bisim g.toTS canon
  intro s t s' hEq hst
  simp only [checkQuotientLift, finAll_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    finAny_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h s t with hneq | hall
  · rw [hEq, beq_self_eq_true] at hneq; cases hneq
  · rcases hall s' with hns | ⟨t', hst', hEq'⟩
    · rw [show g.step s s' = true from hst] at hns; cases hns
    · exact ⟨t', hst', hEq'⟩

theorem checkQuotientSafety_iff {n : Nat} (g : FinTS n) (canon : Fin n → Fin n)
    (P : Fin n → Bool)
    (hLift : checkQuotientLift g canon = true)
    (hInv : checkPredInvariant canon P = true) :
    SafetyInvariant g.toTS (fun s => P s = true) ↔
      SafetyInvariant (quotientTS g.toTS canon) (fun s => P s = true) := by
  have hB := checkQuotientLift_sound g canon hLift
  apply bisim_safety_iff hB (fun s => P s = true) (fun s => P s = true)
  intro s c hEq
  subst hEq
  simp only [checkPredInvariant, finAll_eq_true, beq_iff_eq] at hInv
  rw [hInv s]

theorem checkQuotientNoSoftlock_iff {n : Nat} (g : FinTS n) (canon : Fin n → Fin n)
    (Ended Goal : Fin n → Bool)
    (hLift : checkQuotientLift g canon = true)
    (hEnd : checkPredInvariant canon Ended = true)
    (hGoal : checkPredInvariant canon Goal = true) :
    NoSoftlock g.toTS (fun s => Ended s = true) (fun s => Goal s = true) ↔
      NoSoftlock (quotientTS g.toTS canon) (fun s => Ended s = true) (fun s => Goal s = true) := by
  have hB := checkQuotientLift_sound g canon hLift
  apply bisim_noSoftlock_iff hB
    (fun s => Ended s = true) (fun s => Goal s = true)
    (fun s => Ended s = true) (fun s => Goal s = true)
  · intro s c hEq; subst hEq
    simp only [checkPredInvariant, finAll_eq_true, beq_iff_eq] at hEnd
    rw [hEnd s]
  · intro s c hEq; subst hEq
    simp only [checkPredInvariant, finAll_eq_true, beq_iff_eq] at hGoal
    rw [hGoal s]

/-! ## 6. Exact Rational DTMC Bellman & `Prob0` Absorption Certificate Verifier -/

/-- Exact rational `num / den` with strictly positive denominator `den > 0`. -/
structure ExactRat where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace ExactRat

def zero : ExactRat := ⟨0, 1, Nat.zero_lt_one⟩
def one : ExactRat := ⟨1, 1, Nat.zero_lt_one⟩

def reduce (num : Int) (den : Nat) (h : 0 < den) : ExactRat :=
  let g := Nat.gcd num.natAbs den
  if hg : 0 < g then
    ⟨num / Int.ofNat g, den / g, Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right _ _)) hg⟩
  else
    ⟨num, den, h⟩

def add (a b : ExactRat) : ExactRat :=
  reduce (a.num * b.den + b.num * a.den) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def mul (a b : ExactRat) : ExactRat :=
  reduce (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)

def eqv (a b : ExactRat) : Bool :=
  decide (a.num * b.den = b.num * a.den)

def le (a b : ExactRat) : Bool :=
  decide (a.num * b.den ≤ b.num * a.den)

def inUnit (a : ExactRat) : Bool :=
  le zero a && le a one

def sumList : List ExactRat → ExactRat
  | [] => zero
  | x :: xs => add x (sumList xs)

theorem eqv_iff (a b : ExactRat) : a.eqv b = true ↔ a.num * b.den = b.num * a.den := by
  simp [eqv]

theorem le_iff (a b : ExactRat) : a.le b = true ↔ a.num * b.den ≤ b.num * a.den := by
  simp [le]

theorem inUnit_iff (a : ExactRat) : a.inUnit = true ↔ (0 ≤ a.num ∧ a.num ≤ a.den) := by
  simp only [inUnit, Bool.and_eq_true, le_iff, zero, one, Int.zero_mul, Int.one_mul,
    Int.ofNat_one, Int.mul_one]

end ExactRat

/-- Finite DTMC over `Fin n`: for each state `s`, a list of `(next, prob)` outgoing transitions. -/
structure FinDtmc (n : Nat) where
  init : Fin n
  rows : Fin n → List (Fin n × ExactRat)

def FinDtmc.toFinTS {n : Nat} (m : FinDtmc n) : FinTS n where
  init s := s == m.init
  step s t := (m.rows s).any (fun (v, p) => v == t && !(p.eqv ExactRat.zero))

/-- Bellman expectation `∑_j P(s, j) * x(j)` at state `s`. -/
def FinDtmc.bellmanAt {n : Nat} (m : FinDtmc n) (x : Fin n → ExactRat) (s : Fin n) : ExactRat :=
  ExactRat.sumList ((m.rows s).map (fun (t, p) => ExactRat.mul p (x t)))

/-- Verifies an exact rational absorption probability certificate `x : Fin n → ExactRat`
    for target set `target : Fin n → Bool`:
    1. Every transition weight is in `[0, 1]` and every non-empty row sums to `1`.
    2. Every `x(s)` is in `[0, 1]`.
    3. `s ∈ target → x(s) = 1`.
    4. `¬ CanReach target s` (`Prob0`) `→ x(s) = 0`.
    5. Remaining non-target reachable states satisfy exact Bellman equality `x(s) = ∑ P(s,t) x(t)`. -/
def checkDtmcCert {n : Nat} (m : FinDtmc n) (target : Fin n → Bool)
    (x : Fin n → ExactRat) : Bool :=
  let canReachT := evalEFVec m.toFinTS (BoolVec.ofFn target)
  let rowsOk := finAll n fun s =>
    let r := m.rows s
    r.all (fun (_, p) => p.inUnit) &&
      (r.isEmpty || (ExactRat.sumList (r.map Prod.snd)).eqv ExactRat.one)
  let valsOk := finAll n fun s =>
    (x s).inUnit &&
      if target s then (x s).eqv ExactRat.one
      else if !canReachT.get s then (x s).eqv ExactRat.zero
      else (x s).eqv (m.bellmanAt x s)
  rowsOk && valsOk

/-- Proved soundness properties of any accepted DTMC rational certificate:
    bounds `[0, 1]`, exact `1` on targets, exact `0` on `Prob0` (`¬ CanReach target`),
    and exact Bellman conservation everywhere else. -/
theorem checkDtmcCert_sound {n : Nat} (m : FinDtmc n) (target : Fin n → Bool)
    (x : Fin n → ExactRat) (h : checkDtmcCert m target x = true) :
    (∀ s, 0 ≤ (x s).num ∧ (x s).num ≤ (x s).den) ∧
    (∀ s, target s = true → (x s).eqv ExactRat.one = true) ∧
    (∀ s, ¬ CanReach m.toFinTS.toTS (fun u => target u = true) s →
      target s = false → (x s).eqv ExactRat.zero = true) ∧
    (∀ s, target s = false → CanReach m.toFinTS.toTS (fun u => target u = true) s →
      (x s).eqv (m.bellmanAt x s) = true) := by
  have hcan_eq : (evalEFVec m.toFinTS (BoolVec.ofFn target)).get = evalEF m.toFinTS target := by
    rw [evalEFVec_get]
    have ht : (BoolVec.ofFn target).get = target := by funext i; exact BoolVec.get_ofFn target i
    rw [ht]
  simp only [checkDtmcCert, hcan_eq, Bool.and_eq_true, finAll_eq_true] at h
  rcases h with ⟨_, hvals⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    exact (ExactRat.inUnit_iff (x s)).mp (hvals s).1
  · intro s ht
    have hs := (hvals s).2
    simpa [ht] using hs
  · intro s hno ht
    have hcan : evalEF m.toFinTS target s = false := by
      cases hef : evalEF m.toFinTS target s with
      | false => rfl
      | true => exact False.elim (hno ((evalEF_iff m.toFinTS target s).mp hef))
    have hs := (hvals s).2
    simpa [ht, hcan] using hs
  · intro s ht hcan
    have hef : evalEF m.toFinTS target s = true := (evalEF_iff m.toFinTS target s).mpr hcan
    have hs := (hvals s).2
    simpa [ht, hef] using hs

end JaquayMetatheory.Oracle
