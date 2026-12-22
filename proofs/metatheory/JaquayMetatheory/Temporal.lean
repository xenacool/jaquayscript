namespace JaquayMetatheory.Temporal

/-!
# JaquayScript Temporal, CTL Anti-Softlock, and Counterexample Soundness (Lean 4)

Formalizes the finite-state product transition system `(WorldState × NavMap × Dialogue)`
and proves:
1. Inductive safety invariance (`safety_inductive`)
2. Exact soundness and completeness of backward fixed-point `EF` iteration
   used by `jaquay-checker` (`efIter_sound`, `efIter_complete`)
3. Anti-softlock (`AG (!Ended → EF Goal)`) soundness (`noSoftlock_of_efIter`)
4. Counterexample trace replay soundness (Hard-Core Invariant I5: `counterexample_sound`)
-/

structure TransitionSystem (S : Type u) where
  init : S → Prop
  step : S → S → Prop

/-- Reachable states from `ts.init` via zero or more transitions. -/
inductive Reachable {S : Type u} (ts : TransitionSystem S) : S → Prop where
  | init {s} : ts.init s → Reachable ts s
  | step {s s'} : Reachable ts s → ts.step s s' → Reachable ts s'

/-- Safety invariant (`[] P` / `AG P`): `P` holds in every reachable state. -/
def SafetyInvariant {S : Type u} (ts : TransitionSystem S) (P : S → Prop) : Prop :=
  ∀ s, Reachable ts s → P s

theorem safety_inductive {S : Type u} (ts : TransitionSystem S) (P : S → Prop)
    (hInit : ∀ s, ts.init s → P s)
    (hStep : ∀ s s', P s → ts.step s s' → P s') :
    SafetyInvariant ts P := by
  intro s hReach
  induction hReach with
  | init hi => exact hInit _ hi
  | step _ hst ih => exact hStep _ _ ih hst

/-- Branching-time reachability (`EF Q`): there exists a finite path from `s` to a `Q`-state. -/
inductive CanReach {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) : S → Prop where
  | here {s} : Q s → CanReach ts Q s
  | step {s s'} : ts.step s s' → CanReach ts Q s' → CanReach ts Q s

/-- Backward fixed-point approximation `EF_k Q` computed by `jaquay-checker`. -/
def efIter {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) : Nat → S → Prop
  | 0, s => Q s
  | k + 1, s => efIter ts Q k s ∨ ∃ s', ts.step s s' ∧ efIter ts Q k s'

theorem efIter_mono {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) :
    ∀ k s, efIter ts Q k s → efIter ts Q (k + 1) s :=
  fun _ _ h => Or.inl h

theorem efIter_sound {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) :
    ∀ k s, efIter ts Q k s → CanReach ts Q s
  | 0, _, hq => CanReach.here hq
  | k + 1, _, Or.inl hk => efIter_sound ts Q k _ hk
  | k + 1, _, Or.inr ⟨_, hst, hk⟩ => CanReach.step hst (efIter_sound ts Q k _ hk)

theorem efIter_complete {S : Type u} (ts : TransitionSystem S) (Q : S → Prop)
    {s : S} (h : CanReach ts Q s) :
    ∃ k, efIter ts Q k s := by
  induction h with
  | here hq => exact ⟨0, hq⟩
  | step hst _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, Or.inr ⟨_, hst, hk⟩⟩

/-- Game-design Anti-Softlock property: `AG (!Ended → EF Goal)`. -/
def NoSoftlock {S : Type u} (ts : TransitionSystem S) (Ended Goal : S → Prop) : Prop :=
  ∀ s, Reachable ts s → ¬ Ended s → CanReach ts Goal s

theorem noSoftlock_of_efIter {S : Type u} (ts : TransitionSystem S)
    (Ended Goal : S → Prop) (k : Nat)
    (hCheck : ∀ s, Reachable ts s → ¬ Ended s → efIter ts Goal k s) :
    NoSoftlock ts Ended Goal :=
  fun s hReach hNotEnd => efIter_sound ts Goal k s (hCheck s hReach hNotEnd)

/-- Replayable concrete execution trace starting at `ts.init` and ending at `last`. -/
inductive ValidTrace {S : Type u} (ts : TransitionSystem S) : List S → S → Prop where
  | single {s} : ts.init s → ValidTrace ts [s] s
  | snoc {tr last next} :
      ValidTrace ts tr last →
      ts.step last next →
      ValidTrace ts (tr ++ [next]) next

theorem validTrace_reachable {S : Type u} (ts : TransitionSystem S)
    {tr : List S} {last : S} (h : ValidTrace ts tr last) :
    Reachable ts last := by
  induction h with
  | single hi => exact Reachable.init hi
  | snoc _ hst ih => exact Reachable.step ih hst

/-- Hard-Core Invariant I5: every kernel-replayed counterexample trace genuinely refutes `P`. -/
theorem counterexample_sound {S : Type u} (ts : TransitionSystem S) (P : S → Prop)
    {tr : List S} {bad : S}
    (hTrace : ValidTrace ts tr bad)
    (hViol : ¬ P bad) :
    ¬ SafetyInvariant ts P :=
  fun hInv => hViol (hInv bad (validTrace_reachable ts hTrace))

/-! ## Further CTL operators: `AG`, `EU`, `AF`, `EG` -/

/-- Reflexive-transitive closure of `ts.step` from a given state. -/
inductive ReachFrom {S : Type u} (ts : TransitionSystem S) : S → S → Prop where
  | refl (s : S) : ReachFrom ts s s
  | step {s s' t : S} : ts.step s s' → ReachFrom ts s' t → ReachFrom ts s t

/-- `AG P` at state `s`: `P` holds in every state reachable from `s`. -/
def AllGlobally {S : Type u} (ts : TransitionSystem S) (P : S → Prop) (s : S) : Prop :=
  ∀ t, ReachFrom ts s t → P t

theorem canReach_iff_reachFrom {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) (s : S) :
    CanReach ts Q s ↔ ∃ t, ReachFrom ts s t ∧ Q t := by
  constructor
  · intro h
    induction h with
    | here hq => exact ⟨_, ReachFrom.refl _, hq⟩
    | step hst _ ih =>
      obtain ⟨t, hr, hq⟩ := ih
      exact ⟨t, ReachFrom.step hst hr, hq⟩
  · rintro ⟨t, hr, hq⟩
    induction hr with
    | refl => exact CanReach.here hq
    | step hst _ ih => exact CanReach.step hst (ih hq)

/-- Duality used by `eval_ctl_set` for `AG`: `AG P ≡ ¬ EF ¬P`. -/
theorem ag_iff_not_ef_not {S : Type u} (ts : TransitionSystem S) (P : S → Prop) (s : S) :
    AllGlobally ts P s ↔ ¬ CanReach ts (fun x => ¬ P x) s := by
  rw [canReach_iff_reachFrom]
  constructor
  · rintro hAG ⟨t, hr, hnp⟩
    exact hnp (hAG t hr)
  · intro hNot t hr
    exact Classical.byContradiction fun hnp => hNot ⟨t, hr, hnp⟩

theorem reachFrom_snoc {S : Type u} (ts : TransitionSystem S) {x y z : S}
    (hr : ReachFrom ts x y) (hst : ts.step y z) : ReachFrom ts x z := by
  induction hr with
  | refl => exact ReachFrom.step hst (ReachFrom.refl _)
  | step h1 _ ih => exact ReachFrom.step h1 (ih hst)

/-- `AG P` checked from all initial states is exactly the `SafetyInvariant`. -/
theorem safetyInvariant_iff_ag {S : Type u} (ts : TransitionSystem S) (P : S → Prop) :
    SafetyInvariant ts P ↔ ∀ s, ts.init s → AllGlobally ts P s := by
  constructor
  · intro hInv s hi t hr
    apply hInv
    clear hInv
    have key : ∀ x y, ReachFrom ts x y → Reachable ts x → Reachable ts y := by
      intro x y hxy
      induction hxy with
      | refl => exact id
      | step hst _ ih => exact fun hx => ih (Reachable.step hx hst)
    exact key s t hr (Reachable.init hi)
  · intro hAG s hReach
    have key : ∀ y, Reachable ts y → ∃ x, ts.init x ∧ ReachFrom ts x y := by
      intro y hy
      induction hy with
      | init hi => exact ⟨_, hi, ReachFrom.refl _⟩
      | step _ hst ih =>
        obtain ⟨x, hx, hr⟩ := ih
        exact ⟨x, hx, reachFrom_snoc ts hr hst⟩
    obtain ⟨x, hx, hr⟩ := key s hReach
    exact hAG x hx s hr

/-- `E[P U Q]`: there is a finite path through `P`-states ending in a `Q`-state. -/
inductive ExistsUntil {S : Type u} (ts : TransitionSystem S) (P Q : S → Prop) : S → Prop where
  | here {s} : Q s → ExistsUntil ts P Q s
  | step {s s'} : P s → ts.step s s' → ExistsUntil ts P Q s' → ExistsUntil ts P Q s

/-- Backward least-fixed-point approximation of `E[P U Q]` (the checker's `EU` BFS). -/
def euIter {S : Type u} (ts : TransitionSystem S) (P Q : S → Prop) : Nat → S → Prop
  | 0, s => Q s
  | k + 1, s => euIter ts P Q k s ∨ (P s ∧ ∃ s', ts.step s s' ∧ euIter ts P Q k s')

theorem euIter_mono {S : Type u} (ts : TransitionSystem S) (P Q : S → Prop) :
    ∀ k s, euIter ts P Q k s → euIter ts P Q (k + 1) s :=
  fun _ _ h => Or.inl h

theorem euIter_sound {S : Type u} (ts : TransitionSystem S) (P Q : S → Prop) :
    ∀ k s, euIter ts P Q k s → ExistsUntil ts P Q s
  | 0, _, hq => ExistsUntil.here hq
  | k + 1, _, Or.inl hk => euIter_sound ts P Q k _ hk
  | k + 1, _, Or.inr ⟨hp, _, hst, hk⟩ => ExistsUntil.step hp hst (euIter_sound ts P Q k _ hk)

theorem euIter_complete {S : Type u} (ts : TransitionSystem S) (P Q : S → Prop)
    {s : S} (h : ExistsUntil ts P Q s) :
    ∃ k, euIter ts P Q k s := by
  induction h with
  | here hq => exact ⟨0, hq⟩
  | step hp hst _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, Or.inr ⟨hp, _, hst, hk⟩⟩

/-- `EF` is the special case `E[true U Q]`. -/
theorem canReach_iff_existsUntil_true {S : Type u} (ts : TransitionSystem S) (Q : S → Prop)
    (s : S) : CanReach ts Q s ↔ ExistsUntil ts (fun _ => True) Q s := by
  constructor
  · intro h
    induction h with
    | here hq => exact ExistsUntil.here hq
    | step hst _ ih => exact ExistsUntil.step trivial hst ih
  · intro h
    induction h with
    | here hq => exact CanReach.here hq
    | step _ hst _ ih => exact CanReach.step hst ih

/-- A state is terminal (deadlocked) if it has no successor. -/
def Terminal {S : Type u} (ts : TransitionSystem S) (s : S) : Prop :=
  ∀ s', ¬ ts.step s s'

/-- The checker's maximal-path step relation: real steps, plus a self-loop (stutter) at
terminal states (`eval_ctl_set` comment: "terminal states implicitly stutter on themselves"). -/
def StutterStep {S : Type u} (ts : TransitionSystem S) (s s' : S) : Prop :=
  ts.step s s' ∨ (Terminal ts s ∧ s' = s)

/-- An infinite path of the stutter-closed system. -/
def IsStutterPath {S : Type u} (ts : TransitionSystem S) (π : Nat → S) : Prop :=
  ∀ n, StutterStep ts (π n) (π (n + 1))

/-- Least-fixed-point approximation of `AF Q` as computed by the checker:
add `s` once it has ≥ 1 successor and all successors are already in `Z`. -/
def afIter {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) : Nat → S → Prop
  | 0, s => Q s
  | k + 1, s => afIter ts Q k s ∨ ((∃ s', ts.step s s') ∧ ∀ s', ts.step s s' → afIter ts Q k s')

theorem afIter_mono {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) :
    ∀ k s, afIter ts Q k s → afIter ts Q (k + 1) s :=
  fun _ _ h => Or.inl h

/-- Soundness of the `AF` iteration: on EVERY infinite maximal path (terminal states
stutter) from a state in `afIter k`, `Q` holds within `k` steps. -/
theorem afIter_sound {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) :
    ∀ k (π : Nat → S), IsStutterPath ts π → afIter ts Q k (π 0) → ∃ n, n ≤ k ∧ Q (π n) := by
  intro k
  induction k with
  | zero => intro π _ h; exact ⟨0, Nat.le_refl 0, h⟩
  | succ k ih =>
    intro π hπ h
    rcases h with hk | ⟨⟨s', hs'⟩, hall⟩
    · obtain ⟨n, hn, hq⟩ := ih π hπ hk
      exact ⟨n, by omega, hq⟩
    · have hstep : ts.step (π 0) (π 1) := by
        rcases hπ 0 with h1 | ⟨hterm, _⟩
        · exact h1
        · exact absurd hs' (hterm s')
      have hπ' : IsStutterPath ts (fun n => π (n + 1)) := fun n => hπ (n + 1)
      obtain ⟨n, hn, hq⟩ := ih (fun n => π (n + 1)) hπ' (hall _ hstep)
      exact ⟨n + 1, by omega, hq⟩

/-- `afIter` soundness specialised to plain (non-stuttering) infinite paths. -/
theorem afIter_sound_path {S : Type u} (ts : TransitionSystem S) (Q : S → Prop) (k : Nat)
    (π : Nat → S) (hπ : ∀ n, ts.step (π n) (π (n + 1))) (h : afIter ts Q k (π 0)) :
    ∃ n, Q (π n) := by
  obtain ⟨n, _, hq⟩ := afIter_sound ts Q k π (fun n => Or.inl (hπ n)) h
  exact ⟨n, hq⟩

/-- `EG` from an invariant: if `Inv` implies `P` and every `Inv`-state has a successor in
`Inv`, then from any `Inv`-state there is an infinite path staying inside `P` forever.
(This justifies keeping the checker's greatest-fixed-point set `Z` as `EG` witnesses.) -/
theorem eg_of_invariant_step {S : Type u} (ts : TransitionSystem S) (P Inv : S → Prop)
    (hP : ∀ s, Inv s → P s)
    (hStep : ∀ s, Inv s → ∃ s', ts.step s s' ∧ Inv s')
    (s : S) (hs : Inv s) :
    ∃ π : Nat → S, π 0 = s ∧ ∀ n, ts.step (π n) (π (n + 1)) ∧ P (π n) := by
  let next : {x // Inv x} → {x // Inv x} := fun x =>
    ⟨Classical.choose (hStep x.1 x.2), (Classical.choose_spec (hStep x.1 x.2)).2⟩
  let seq : Nat → {x // Inv x} := fun n => Nat.repeat next n ⟨s, hs⟩
  refine ⟨fun n => (seq n).1, rfl, fun n => ⟨?_, hP _ (seq n).2⟩⟩
  show ts.step (seq n).1 (next (seq n)).1
  exact (Classical.choose_spec (hStep (seq n).1 (seq n).2)).1

/-! ## Labeled transition systems, infinite runs, and fairness

Fairness constraints (`weak_fair` / `strong_fair`) refer to actions, so we work with a
labeled transition system. An action *selector* is a predicate on labels (the checker's
`label_matches_selector`, which matches e.g. `FightGuard` against `FightGuard::Win`). -/

structure LTS (S : Type u) (A : Type v) where
  init : S → Prop
  step : S → A → S → Prop

/-- Forget labels. -/
def LTS.toTS {S : Type u} {A : Type v} (ts : LTS S A) : TransitionSystem S where
  init := ts.init
  step := fun s s' => ∃ a, ts.step s a s'

variable {S : Type u} {A : Type v}

/-- Some action matching `sel` is enabled in `s`. -/
def Enabled (ts : LTS S A) (sel : A → Prop) (s : S) : Prop :=
  ∃ a s', sel a ∧ ts.step s a s'

/-- `s` has no outgoing transition at all. -/
def Deadlocked (ts : LTS S A) (s : S) : Prop :=
  ∀ a s', ¬ ts.step s a s'

/-- One step of an infinite run: a real labeled transition, or a stutter (`none`) at a
deadlocked state (the checker treats terminal states as stuttering forever). -/
def RunStep (ts : LTS S A) (s : S) : Option A → S → Prop
  | some a, s' => ts.step s a s'
  | none, s' => Deadlocked ts s ∧ s' = s

/-- An infinite run of `ts`. -/
structure Run (ts : LTS S A) where
  st : Nat → S
  act : Nat → Option A
  valid : ∀ n, RunStep ts (st n) (act n) (st (n + 1))

/-- At position `n` the run takes an action matching `sel`. -/
def Run.Taken {ts : LTS S A} (r : Run ts) (sel : A → Prop) (n : Nat) : Prop :=
  ∃ a, r.act n = some a ∧ sel a

/-- Weak fairness `WF(sel)`: `◇□ enabled → □◇ taken`. -/
def WeakFair {ts : LTS S A} (r : Run ts) (sel : A → Prop) : Prop :=
  (∃ N, ∀ n, N ≤ n → Enabled ts sel (r.st n)) → ∀ N, ∃ n, N ≤ n ∧ r.Taken sel n

/-- Strong fairness `SF(sel)`: `□◇ enabled → □◇ taken`. -/
def StrongFair {ts : LTS S A} (r : Run ts) (sel : A → Prop) : Prop :=
  (∀ N, ∃ n, N ≤ n ∧ Enabled ts sel (r.st n)) → ∀ N, ∃ n, N ≤ n ∧ r.Taken sel n

theorem strongFair_implies_weakFair {ts : LTS S A} (r : Run ts) (sel : A → Prop)
    (h : StrongFair r sel) : WeakFair r sel := by
  rintro ⟨N, hN⟩
  apply h
  intro M
  exact ⟨max N M, Nat.le_max_right N M, hN _ (Nat.le_max_left N M)⟩

inductive FairnessKind where
  | weak
  | strong

structure FairnessClause (A : Type v) where
  kind : FairnessKind
  sel : A → Prop

def ClauseFair {ts : LTS S A} (r : Run ts) (c : FairnessClause A) : Prop :=
  match c.kind with
  | .weak => WeakFair r c.sel
  | .strong => StrongFair r c.sel

/-- A run is fair w.r.t. a list of fairness clauses. -/
def FairRun {ts : LTS S A} (F : List (FairnessClause A)) (r : Run ts) : Prop :=
  ∀ c ∈ F, ClauseFair r c

/-- `eventually Q` under fairness `F`: every fair run from an initial state visits `Q`. -/
def EventuallyHolds (ts : LTS S A) (F : List (FairnessClause A)) (Q : S → Prop) : Prop :=
  ∀ r : Run ts, ts.init (r.st 0) → FairRun F r → ∃ n, Q (r.st n)

/-- `P ~> Q` under fairness `F`: on every fair run from an initial state, every `P`-position
is followed (now or later) by a `Q`-position. -/
def LeadsToHolds (ts : LTS S A) (F : List (FairnessClause A)) (P Q : S → Prop) : Prop :=
  ∀ r : Run ts, ts.init (r.st 0) → FairRun F r → ∀ n, P (r.st n) → ∃ k, n ≤ k ∧ Q (r.st k)

/-! ### Lasso counterexamples

A lasso is a finite labeled execution `st 0 --act 0--> st 1 --> ... --> st (m+p)` starting
in an initial state, whose last state closes the loop back to position `m`
(`st (m+p) = st m`, period `p > 0`). The checker emits exactly this shape: a BFS stem to the
fair SCC entry plus a closed fair walk inside the SCC. -/

structure Lasso (ts : LTS S A) where
  stemLen : Nat
  period : Nat
  period_pos : 0 < period
  st : Nat → S
  act : Nat → A
  init : ts.init (st 0)
  steps : ∀ n, n < stemLen + period → ts.step (st n) (act n) (st (n + 1))
  closes : st (stemLen + period) = st stemLen

namespace Lasso

variable {ts : LTS S A} (L : Lasso ts)

/-- Position in the finite lasso visited at time `n` of the unrolled infinite run. -/
def idx : Nat → Nat
  | 0 => 0
  | n + 1 => if idx n + 1 = L.stemLen + L.period then L.stemLen else idx n + 1

theorem idx_lt (n : Nat) : L.idx n < L.stemLen + L.period := by
  have := L.period_pos
  induction n with
  | zero => show 0 < _; omega
  | succ n ih =>
    show (if L.idx n + 1 = L.stemLen + L.period then L.stemLen else L.idx n + 1) < _
    split <;> omega

theorem idx_ge_min (n : Nat) : min n L.stemLen ≤ L.idx n := by
  induction n with
  | zero => show min 0 L.stemLen ≤ 0; omega
  | succ n ih =>
    show _ ≤ (if L.idx n + 1 = L.stemLen + L.period then L.stemLen else L.idx n + 1)
    split <;> omega

theorem idx_of_lt (n : Nat) (h : n < L.stemLen + L.period) : L.idx n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (if L.idx n + 1 = L.stemLen + L.period then L.stemLen else L.idx n + 1) = n + 1
    rw [ih (by omega)]
    split <;> omega

/-- Walking forward inside the lasso positions. -/
theorem idx_add (n i j : Nat) (hi : L.idx n = i) (hij : i ≤ j)
    (hj : j < L.stemLen + L.period) : L.idx (n + (j - i)) = j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simpa using hi
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have : n + (i + (d + 1) - i) = (n + (i + d - i)) + 1 := by omega
    rw [this]
    show (if L.idx (n + (i + d - i)) + 1 = L.stemLen + L.period then L.stemLen
      else L.idx (n + (i + d - i)) + 1) = _
    rw [h1]
    split <;> omega

/-- Every cycle position is visited infinitely often by the unrolled run. -/
theorem idx_recurrent (j : Nat) (hj1 : L.stemLen ≤ j) (hj2 : j < L.stemLen + L.period)
    (N : Nat) : ∃ n, N ≤ n ∧ L.idx n = j := by
  let N' := max N L.stemLen
  have hge : L.stemLen ≤ L.idx N' := by
    have := L.idx_ge_min N'
    have : min N' L.stemLen = L.stemLen := by omega
    omega
  have hlt := L.idx_lt N'
  by_cases hij : L.idx N' ≤ j
  · exact ⟨N' + (j - L.idx N'), by omega, L.idx_add N' _ j rfl hij hj2⟩
  · -- walk to the last cycle position, wrap to `stemLen`, then walk to `j`
    let last := L.stemLen + L.period - 1
    have hlast : L.idx (N' + (last - L.idx N')) = last :=
      L.idx_add N' _ last rfl (by omega) (by omega)
    have hwrap : L.idx (N' + (last - L.idx N') + 1) = L.stemLen := by
      show (if L.idx (N' + (last - L.idx N')) + 1 = L.stemLen + L.period then L.stemLen
        else L.idx (N' + (last - L.idx N')) + 1) = _
      rw [hlast]
      have := L.period_pos
      split <;> omega
    exact ⟨N' + (last - L.idx N') + 1 + (j - L.stemLen), by omega,
      L.idx_add _ _ j hwrap hj1 hj2⟩

/-- The infinite run obtained by unrolling the lasso. -/
def toRun : Run ts where
  st n := L.st (L.idx n)
  act n := some (L.act (L.idx n))
  valid n := by
    show ts.step (L.st (L.idx n)) (L.act (L.idx n)) (L.st (L.idx (n + 1)))
    have hstep := L.steps (L.idx n) (L.idx_lt n)
    show ts.step _ _ (L.st (if L.idx n + 1 = L.stemLen + L.period then L.stemLen
      else L.idx n + 1))
    split
    · rename_i h
      rw [← L.closes, ← h]
      exact hstep
    · exact hstep

theorem toRun_init : ts.init (L.toRun.st 0) := L.init

/-- Cycle positions are `stemLen ≤ j < stemLen + period`. -/
def InCycle (j : Nat) : Prop := L.stemLen ≤ j ∧ j < L.stemLen + L.period

/-- Fairness of a single clause, checked finitely on the cycle exactly as the checker does
(`find_fair_cycle_or_stutter`): the selected action is taken inside the cycle, or
- (weak) it is disabled in at least one cycle state,
- (strong) it is disabled in every cycle state. -/
def CycleClauseFair (c : FairnessClause A) : Prop :=
  (∃ j, L.InCycle j ∧ c.sel (L.act j)) ∨
  match c.kind with
  | .weak => ∃ j, L.InCycle j ∧ ¬ Enabled ts c.sel (L.st j)
  | .strong => ∀ j, L.InCycle j → ¬ Enabled ts c.sel (L.st j)

def CycleFair (F : List (FairnessClause A)) : Prop :=
  ∀ c ∈ F, L.CycleClauseFair c

theorem taken_recurrent (sel : A → Prop) (j : Nat) (hj : L.InCycle j) (hsel : sel (L.act j)) :
    ∀ N, ∃ n, N ≤ n ∧ L.toRun.Taken sel n := by
  intro N
  obtain ⟨n, hn, hidx⟩ := L.idx_recurrent j hj.1 hj.2 N
  refine ⟨n, hn, L.act j, ?_, hsel⟩
  show some (L.act (L.idx n)) = some (L.act j)
  rw [hidx]

/-- Finite cycle fairness implies genuine (infinite-run) fairness of the unrolled lasso. -/
theorem toRun_fair (F : List (FairnessClause A)) (hF : L.CycleFair F) : FairRun F L.toRun := by
  intro c hc
  have h := hF c hc
  unfold ClauseFair
  unfold CycleClauseFair at h
  cases hk : c.kind with
  | weak =>
    rw [hk] at h
    intro _ N
    rcases h with ⟨j, hj, hsel⟩ | ⟨j, hj, hdis⟩
    · exact L.taken_recurrent c.sel j hj hsel N
    · exfalso
      rename_i hEn
      obtain ⟨M, hM⟩ := hEn
      obtain ⟨n, hn, hidx⟩ := L.idx_recurrent j hj.1 hj.2 M
      have := hM n hn
      apply hdis
      have e : L.toRun.st n = L.st j := by
        show L.st (L.idx n) = L.st j
        rw [hidx]
      rw [e] at this
      exact this
  | strong =>
    rw [hk] at h
    intro hInf N
    rcases h with ⟨j, hj, hsel⟩ | hdis
    · exact L.taken_recurrent c.sel j hj hsel N
    · exfalso
      obtain ⟨n, hn, hen⟩ := hInf L.stemLen
      have hge : L.stemLen ≤ L.idx n := by
        have := L.idx_ge_min n
        have : min n L.stemLen = L.stemLen := by omega
        omega
      exact hdis (L.idx n) ⟨hge, L.idx_lt n⟩ hen

end Lasso

/-- Lasso counterexample soundness for `eventually Q` under fairness: a lasso from an
initial state whose states all avoid `Q`, and whose cycle satisfies every fairness clause,
GENUINELY refutes `eventually Q` (i.e. there is a fair infinite run that never visits `Q`). -/
theorem fairLasso_refutes_eventually {ts : LTS S A} (F : List (FairnessClause A))
    (Q : S → Prop) (L : Lasso ts) (hFair : L.CycleFair F)
    (hNotQ : ∀ j, j ≤ L.stemLen + L.period → ¬ Q (L.st j)) :
    ¬ EventuallyHolds ts F Q := by
  intro hEv
  obtain ⟨n, hq⟩ := hEv L.toRun L.toRun_init (L.toRun_fair F hFair)
  exact hNotQ (L.idx n) (Nat.le_of_lt (L.idx_lt n)) hq

/-- Lasso counterexample soundness for `P ~> Q` under fairness: if position `i` of the stem
satisfies `P`, and from `i` on every lasso state avoids `Q`, then `P ~> Q` is refuted. -/
theorem fairLasso_refutes_leadsTo {ts : LTS S A} (F : List (FairnessClause A))
    (P Q : S → Prop) (L : Lasso ts) (hFair : L.CycleFair F)
    (i : Nat) (hi : i ≤ L.stemLen) (hP : P (L.st i))
    (hNotQ : ∀ j, i ≤ j → j ≤ L.stemLen + L.period → ¬ Q (L.st j)) :
    ¬ LeadsToHolds ts F P Q := by
  intro hLT
  have hidx_i : L.idx i = i := L.idx_of_lt i (by have := L.period_pos; omega)
  have hPi : P (L.toRun.st i) := by
    show P (L.st (L.idx i))
    rw [hidx_i]
    exact hP
  obtain ⟨k, hik, hq⟩ := hLT L.toRun L.toRun_init (L.toRun_fair F hFair) i hPi
  have hge : i ≤ L.idx k := by
    have := L.idx_ge_min k
    omega
  exact hNotQ (L.idx k) hge (Nat.le_of_lt (L.idx_lt k)) hq

/-! ### Deadlock (terminal stutter) counterexamples

The checker's other counterexample shape: a finite stem ending in a deadlocked state, which
stutters forever. Such a run is fair under ANY fairness constraints (nothing is enabled). -/

structure DeadlockStem (ts : LTS S A) where
  len : Nat
  st : Nat → S
  act : Nat → A
  init : ts.init (st 0)
  steps : ∀ n, n < len → ts.step (st n) (act n) (st (n + 1))
  dead : Deadlocked ts (st len)

namespace DeadlockStem

variable {ts : LTS S A} (D : DeadlockStem ts)

def toRun : Run ts where
  st n := D.st (min n D.len)
  act n := if n < D.len then some (D.act n) else none
  valid n := by
    by_cases h : n < D.len
    · show RunStep ts _ (if n < D.len then some (D.act n) else none) _
      simp only [h, ↓reduceIte]
      have e1 : min n D.len = n := by omega
      have e2 : min (n + 1) D.len = n + 1 := by omega
      show ts.step (D.st (min n D.len)) (D.act n) (D.st (min (n + 1) D.len))
      rw [e1, e2]
      exact D.steps n h
    · show RunStep ts _ (if n < D.len then some (D.act n) else none) _
      simp only [h, ↓reduceIte]
      have e1 : min n D.len = D.len := by omega
      have e2 : min (n + 1) D.len = D.len := by omega
      show Deadlocked ts (D.st (min n D.len)) ∧ D.st (min (n + 1) D.len) = D.st (min n D.len)
      rw [e1, e2]
      exact ⟨D.dead, rfl⟩

theorem toRun_fair (F : List (FairnessClause A)) : FairRun F D.toRun := by
  have hNotEn : ∀ sel n, D.len ≤ n → ¬ Enabled ts sel (D.toRun.st n) := by
    rintro sel n hn ⟨a, s', _, hst⟩
    have e : min n D.len = D.len := by omega
    have : D.toRun.st n = D.st D.len := by
      show D.st (min n D.len) = _
      rw [e]
    rw [this] at hst
    exact D.dead a s' hst
  have hSF : ∀ sel, StrongFair D.toRun sel := by
    intro sel hInf N
    exfalso
    obtain ⟨n, hn, hen⟩ := hInf D.len
    exact hNotEn sel n hn hen
  intro c _
  unfold ClauseFair
  cases c.kind with
  | weak => exact strongFair_implies_weakFair _ _ (hSF _)
  | strong => exact hSF _

end DeadlockStem

theorem deadlockStem_refutes_eventually {ts : LTS S A} (F : List (FairnessClause A))
    (Q : S → Prop) (D : DeadlockStem ts) (hNotQ : ∀ j, j ≤ D.len → ¬ Q (D.st j)) :
    ¬ EventuallyHolds ts F Q := by
  intro hEv
  obtain ⟨n, hq⟩ := hEv D.toRun D.init (D.toRun_fair F)
  exact hNotQ (min n D.len) (Nat.min_le_right n D.len) hq

/-! ## Stage C: Extended CTL (`EX`/`AX`/`AR`) and Nested LTL (`[]<>`, `<>[]`) -/

/-- Every state has at least one `StutterStep` successor (real transition or terminal stutter). -/
theorem stutterStep_total {S : Type u} (ts : TransitionSystem S) (s : S) :
    ∃ s', StutterStep ts s s' := by
  by_cases h : ∃ s', ts.step s s'
  · obtain ⟨s', hs'⟩ := h
    exact ⟨s', Or.inl hs'⟩
  · refine ⟨s, Or.inr ⟨?_, rfl⟩⟩
    intro s' hst
    exact h ⟨s', hst⟩

/-- `EX P` under terminal-state stuttering: some `StutterStep` successor satisfies `P`. -/
def ExistsNext {S : Type u} (ts : TransitionSystem S) (P : S → Prop) (s : S) : Prop :=
  ∃ s', StutterStep ts s s' ∧ P s'

/-- `AX P` under terminal-state stuttering: every `StutterStep` successor satisfies `P`. -/
def AllNext {S : Type u} (ts : TransitionSystem S) (P : S → Prop) (s : S) : Prop :=
  ∀ s', StutterStep ts s s' → P s'

/-- Exact CTL next-step duality: `AX P ≡ ¬ EX ¬P` (under terminal-state stuttering). -/
theorem ex_ax_dual {S : Type u} (ts : TransitionSystem S) (P : S → Prop) (s : S) :
    AllNext ts P s ↔ ¬ ExistsNext ts (fun x => ¬ P x) s := by
  constructor
  · rintro hAX ⟨s', hst, hnp⟩
    exact hnp (hAX s' hst)
  · intro hNot s' hst
    exact Classical.byContradiction fun hnp => hNot ⟨s', hst, hnp⟩

/-- `E[P U Q]` over the stutter-closed step relation `StutterStep`. -/
inductive ExistsUntilStutter {S : Type u} (ts : TransitionSystem S) (P Q : S → Prop) : S → Prop where
  | here {s} : Q s → ExistsUntilStutter ts P Q s
  | step {s s'} : P s → StutterStep ts s s' → ExistsUntilStutter ts P Q s' → ExistsUntilStutter ts P Q s

/-- `A[P R Q]` (All Release) on stutter-closed infinite paths: on every infinite path starting
at `s`, `Q` holds at every step `k` unless `P` already held at some strictly earlier step `j < k`. -/
def AllRelease {S : Type u} (ts : TransitionSystem S) (P Q : S → Prop) (s : S) : Prop :=
  ∀ π : Nat → S, IsStutterPath ts π → π 0 = s →
    ∀ k, (∀ j, j < k → ¬ P (π j)) → Q (π k)

/-- Any state has an infinite stutter-closed path starting from it. -/
private theorem exists_stutterPath {S : Type u} (ts : TransitionSystem S) (s : S) :
    ∃ π : Nat → S, IsStutterPath ts π ∧ π 0 = s := by
  let next : S → S := fun x => Classical.choose (stutterStep_total ts x)
  refine ⟨fun n => Nat.repeat next n s, ?_, rfl⟩
  intro n
  show StutterStep ts (Nat.repeat next n s) (next (Nat.repeat next n s))
  exact Classical.choose_spec (stutterStep_total ts (Nat.repeat next n s))

/-- Exact CTL Release/Until duality used by explicit & symbolic ROBBD checkers:
`A[P R Q] ≡ ¬ E[¬P U ¬Q]` under terminal-state stuttering. -/
theorem ar_iff_not_eu_not {S : Type u} (ts : TransitionSystem S) (P Q : S → Prop) (s : S) :
    AllRelease ts P Q s ↔ ¬ ExistsUntilStutter ts (fun x => ¬ P x) (fun x => ¬ Q x) s := by
  constructor
  · intro hAR hEU
    have hRefute : ∀ x, ExistsUntilStutter ts (fun y => ¬ P y) (fun y => ¬ Q y) x →
        ∃ π : Nat → S, IsStutterPath ts π ∧ π 0 = x ∧
          ∃ k, (∀ j, j < k → ¬ P (π j)) ∧ ¬ Q (π k) := by
      intro x h
      induction h with
      | here hnq =>
        obtain ⟨π, hπ, h0⟩ := exists_stutterPath ts _
        refine ⟨π, hπ, h0, 0, ?_, ?_⟩
        · intro j hj; omega
        · rw [h0]; exact hnq
      | @step a b hnp hst _ ih =>
        obtain ⟨π, hπ, h0, k, hpre, hnq⟩ := ih
        let π' : Nat → S := fun n => match n with | 0 => a | m + 1 => π m
        refine ⟨π', ?_, rfl, k + 1, ?_, hnq⟩
        · intro n
          cases n with
          | zero => show StutterStep ts a (π 0); rw [h0]; exact hst
          | succ m => exact hπ m
        · intro j hj
          cases j with
          | zero => exact hnp
          | succ m => exact hpre m (by omega)
    obtain ⟨π, hπ, h0, k, hpre, hnq⟩ := hRefute s hEU
    exact hnq (hAR π hπ h0 k hpre)
  · intro hNot π hπ h0 k hpre
    exact Classical.byContradiction fun hnq => by
      have hEU_at : ∀ m, m ≤ k →
          ExistsUntilStutter ts (fun x => ¬ P x) (fun x => ¬ Q x) (π (k - m)) := by
        intro m
        induction m with
        | zero =>
          intro _
          have : k - 0 = k := by omega
          rw [this]
          exact ExistsUntilStutter.here hnq
        | succ m ih =>
          intro hmk
          have hstep : StutterStep ts (π (k - (m + 1))) (π (k - m)) := by
            have : k - (m + 1) + 1 = k - m := by omega
            rw [← this]
            exact hπ (k - (m + 1))
          have hlt : k - (m + 1) < k := by omega
          exact ExistsUntilStutter.step (hpre _ hlt) hstep (ih (by omega))
      have h0' : ExistsUntilStutter ts (fun x => ¬ P x) (fun x => ¬ Q x) (π 0) := by
        have := hEU_at k (Nat.le_refl k)
        simpa using this
      rw [h0] at h0'
      exact hNot h0'

/-- `[]<> Q` (Always Eventually `Q` / recurrence) under fairness `F`. -/
def AlwaysEventuallyHolds (ts : LTS S A) (F : List (FairnessClause A)) (Q : S → Prop) : Prop :=
  ∀ r : Run ts, ts.init (r.st 0) → FairRun F r → ∀ N, ∃ n, N ≤ n ∧ Q (r.st n)

/-- `<>[] Q` (Eventually Always `Q` / persistence) under fairness `F`. -/
def EventuallyAlwaysHolds (ts : LTS S A) (F : List (FairnessClause A)) (Q : S → Prop) : Prop :=
  ∀ r : Run ts, ts.init (r.st 0) → FairRun F r → ∃ N, ∀ n, N ≤ n → Q (r.st n)

/-- Soundness of fair lasso counterexamples for `[]<> Q`: if every cycle state of a fair
lasso avoids `Q`, then `[]<> Q` is genuinely refuted on the unrolled fair run. -/
theorem fairLasso_refutes_alwaysEventually {ts : LTS S A} (F : List (FairnessClause A))
    (Q : S → Prop) (L : Lasso ts) (hFair : L.CycleFair F)
    (hCycleNotQ : ∀ j, L.InCycle j → ¬ Q (L.st j)) :
    ¬ AlwaysEventuallyHolds ts F Q := by
  intro hAE
  obtain ⟨n, hn, hq⟩ := hAE L.toRun L.toRun_init (L.toRun_fair F hFair) L.stemLen
  have hge : L.stemLen ≤ L.idx n := by
    have := L.idx_ge_min n
    have : min n L.stemLen = L.stemLen := by omega
    omega
  exact hCycleNotQ (L.idx n) ⟨hge, L.idx_lt n⟩ hq

/-- Soundness of fair lasso counterexamples for `<>[] Q`: if at least one cycle state of a
fair lasso violates `Q`, then `<>[] Q` is genuinely refuted on the unrolled fair run. -/
theorem fairLasso_refutes_eventuallyAlways {ts : LTS S A} (F : List (FairnessClause A))
    (Q : S → Prop) (L : Lasso ts) (hFair : L.CycleFair F)
    (j : Nat) (hj : L.InCycle j) (hNotQ : ¬ Q (L.st j)) :
    ¬ EventuallyAlwaysHolds ts F Q := by
  intro hEA
  obtain ⟨N, hN⟩ := hEA L.toRun L.toRun_init (L.toRun_fair F hFair)
  obtain ⟨n, hn, hidx⟩ := L.idx_recurrent j hj.1 hj.2 N
  have hq : Q (L.toRun.st n) := hN n hn
  have heq : L.toRun.st n = L.st j := by
    show L.st (L.idx n) = L.st j
    rw [hidx]
  rw [heq] at hq
  exact hNotQ hq

end JaquayMetatheory.Temporal
