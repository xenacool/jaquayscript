import JaquayMetatheory.Temporal

namespace JaquayMetatheory.Reduction

open JaquayMetatheory.Temporal

/-!
# Quotient Bisimulation & Symmetry Reduction Soundness (Lean 4)

Formalizes the exact bisimulation relation induced by `symmetric enum` orbit
canonicalization (`crates/jaquay-checker/src/symmetry.rs`) and proves:
1. Bisimulation preserves reachability in both directions (`bisim_reachable_fwd`, `bisim_reachable_bwd`)
2. Bisimulation preserves safety invariants (`bisim_safety_iff`)
3. Bisimulation preserves branching-time reachability `EF` (`bisim_canReach_iff`)
4. Bisimulation preserves anti-softlock `AG (!Ended → EF Goal)` (`bisim_noSoftlock_iff`)
5. Direct quotient-canonicalization soundness (`quotient_symmetry_safety_iff`, `quotient_symmetry_noSoftlock_iff`)
-/

/-- Strong bisimulation between two transition systems `ts1` and `ts2`. -/
structure Bisim {S1 S2 : Type u}
    (ts1 : TransitionSystem S1) (ts2 : TransitionSystem S2)
    (R : S1 → S2 → Prop) : Prop where
  init_fwd : ∀ s1, ts1.init s1 → ∃ s2, ts2.init s2 ∧ R s1 s2
  init_bwd : ∀ s2, ts2.init s2 → ∃ s1, ts1.init s1 ∧ R s1 s2
  step_fwd : ∀ s1 s2 s1', R s1 s2 → ts1.step s1 s1' → ∃ s2', ts2.step s2 s2' ∧ R s1' s2'
  step_bwd : ∀ s1 s2 s2', R s1 s2 → ts2.step s2 s2' → ∃ s1', ts1.step s1 s1' ∧ R s1' s2'

theorem bisim_reachable_fwd {S1 S2 : Type u}
    {ts1 : TransitionSystem S1} {ts2 : TransitionSystem S2} {R : S1 → S2 → Prop}
    (hB : Bisim ts1 ts2 R) {s1 : S1} (hR : Reachable ts1 s1) :
    ∃ s2, Reachable ts2 s2 ∧ R s1 s2 := by
  induction hR with
  | init hi =>
    rcases hB.init_fwd _ hi with ⟨s2, hi2, hRel⟩
    exact ⟨s2, Reachable.init hi2, hRel⟩
  | step _ hst ih =>
    rcases ih with ⟨s2, hr2, hRel⟩
    rcases hB.step_fwd _ _ _ hRel hst with ⟨s2', hst2, hRel'⟩
    exact ⟨s2', Reachable.step hr2 hst2, hRel'⟩

theorem bisim_reachable_bwd {S1 S2 : Type u}
    {ts1 : TransitionSystem S1} {ts2 : TransitionSystem S2} {R : S1 → S2 → Prop}
    (hB : Bisim ts1 ts2 R) {s2 : S2} (hR : Reachable ts2 s2) :
    ∃ s1, Reachable ts1 s1 ∧ R s1 s2 := by
  induction hR with
  | init hi =>
    rcases hB.init_bwd _ hi with ⟨s1, hi1, hRel⟩
    exact ⟨s1, Reachable.init hi1, hRel⟩
  | step _ hst ih =>
    rcases ih with ⟨s1, hr1, hRel⟩
    rcases hB.step_bwd _ _ _ hRel hst with ⟨s1', hst1, hRel'⟩
    exact ⟨s1', Reachable.step hr1 hst1, hRel'⟩

theorem bisim_safety_iff {S1 S2 : Type u}
    {ts1 : TransitionSystem S1} {ts2 : TransitionSystem S2} {R : S1 → S2 → Prop}
    (hB : Bisim ts1 ts2 R)
    (P1 : S1 → Prop) (P2 : S2 → Prop)
    (hPres : ∀ s1 s2, R s1 s2 → (P1 s1 ↔ P2 s2)) :
    SafetyInvariant ts1 P1 ↔ SafetyInvariant ts2 P2 := by
  constructor
  · intro hSafe1 s2 hr2
    rcases bisim_reachable_bwd hB hr2 with ⟨s1, hr1, hRel⟩
    exact (hPres s1 s2 hRel).mp (hSafe1 s1 hr1)
  · intro hSafe2 s1 hr1
    rcases bisim_reachable_fwd hB hr1 with ⟨s2, hr2, hRel⟩
    exact (hPres s1 s2 hRel).mpr (hSafe2 s2 hr2)

theorem bisim_canReach_fwd {S1 S2 : Type u}
    {ts1 : TransitionSystem S1} {ts2 : TransitionSystem S2} {R : S1 → S2 → Prop}
    (hB : Bisim ts1 ts2 R)
    (G1 : S1 → Prop) (G2 : S2 → Prop)
    (hGoal : ∀ s1 s2, R s1 s2 → (G1 s1 ↔ G2 s2))
    {s1 : S1} (hC : CanReach ts1 G1 s1) :
    ∀ s2, R s1 s2 → CanReach ts2 G2 s2 := by
  induction hC with
  | here hg =>
    intro s2 hRel
    exact CanReach.here ((hGoal _ _ hRel).mp hg)
  | step hst _ ih =>
    intro s2 hRel
    rcases hB.step_fwd _ _ _ hRel hst with ⟨s2', hst2, hRel'⟩
    exact CanReach.step hst2 (ih s2' hRel')

theorem bisim_canReach_bwd {S1 S2 : Type u}
    {ts1 : TransitionSystem S1} {ts2 : TransitionSystem S2} {R : S1 → S2 → Prop}
    (hB : Bisim ts1 ts2 R)
    (G1 : S1 → Prop) (G2 : S2 → Prop)
    (hGoal : ∀ s1 s2, R s1 s2 → (G1 s1 ↔ G2 s2))
    {s2 : S2} (hC : CanReach ts2 G2 s2) :
    ∀ s1, R s1 s2 → CanReach ts1 G1 s1 := by
  induction hC with
  | here hg =>
    intro s1 hRel
    exact CanReach.here ((hGoal _ _ hRel).mpr hg)
  | step hst _ ih =>
    intro s1 hRel
    rcases hB.step_bwd _ _ _ hRel hst with ⟨s1', hst1, hRel'⟩
    exact CanReach.step hst1 (ih s1' hRel')

theorem bisim_noSoftlock_iff {S1 S2 : Type u}
    {ts1 : TransitionSystem S1} {ts2 : TransitionSystem S2} {R : S1 → S2 → Prop}
    (hB : Bisim ts1 ts2 R)
    (E1 G1 : S1 → Prop) (E2 G2 : S2 → Prop)
    (hEnd : ∀ s1 s2, R s1 s2 → (E1 s1 ↔ E2 s2))
    (hGoal : ∀ s1 s2, R s1 s2 → (G1 s1 ↔ G2 s2)) :
    NoSoftlock ts1 E1 G1 ↔ NoSoftlock ts2 E2 G2 := by
  constructor
  · intro hNS1 s2 hr2 hNotEnd2
    rcases bisim_reachable_bwd hB hr2 with ⟨s1, hr1, hRel⟩
    have hNotEnd1 : ¬ E1 s1 := fun he1 => hNotEnd2 ((hEnd s1 s2 hRel).mp he1)
    exact bisim_canReach_fwd hB G1 G2 hGoal (hNS1 s1 hr1 hNotEnd1) s2 hRel
  · intro hNS2 s1 hr1 hNotEnd1
    rcases bisim_reachable_fwd hB hr1 with ⟨s2, hr2, hRel⟩
    have hNotEnd2 : ¬ E2 s2 := fun he2 => hNotEnd1 ((hEnd s1 s2 hRel).mpr he2)
    exact bisim_canReach_bwd hB G1 G2 hGoal (hNS2 s2 hr2 hNotEnd2) s1 hRel

/-- Quotient transition system induced by a canonicalization map `canon : S → S`
    (such as `symmetry::canonicalize_state` sorting `symmetric enum` signatures). -/
def quotientTS {S : Type u} (ts : TransitionSystem S) (canon : S → S) : TransitionSystem S where
  init := fun c => ∃ s, ts.init s ∧ canon s = c
  step := fun c c' => ∃ s s', canon s = c ∧ ts.step s s' ∧ canon s' = c'

/-- When `canon` is a transition-system homomorphism with the lifting property
    (every step from `s` lifts from any equivalent `t` with `canon t = canon s`,
    which holds for every equivariant `S_n` symmetry orbit map), `fun s c => canon s = c`
    is an exact strong bisimulation between `ts` and `quotientTS ts canon`. -/
theorem quotient_bisim {S : Type u} (ts : TransitionSystem S) (canon : S → S)
    (hLift : ∀ s t s', canon s = canon t → ts.step s s' →
      ∃ t', ts.step t t' ∧ canon t' = canon s') :
    Bisim ts (quotientTS ts canon) (fun s c => canon s = c) where
  init_fwd := fun s hi => ⟨canon s, ⟨s, hi, rfl⟩, rfl⟩
  init_bwd := fun _ ⟨s, hi, hEq⟩ => ⟨s, hi, hEq⟩
  step_fwd := fun s _ s' hEq hst => ⟨canon s', ⟨s, s', hEq, hst, rfl⟩, rfl⟩
  step_bwd := fun t c c' hEq ⟨s, s', hsc, hst, hs'c'⟩ => by
    have hstEq : canon s = canon t := hsc.trans hEq.symm
    rcases hLift s t s' hstEq hst with ⟨t', hst', htc'⟩
    exact ⟨t', hst', htc'.trans hs'c'⟩

/-- **Symmetry Quotient Soundness for Safety Invariants (`AG P`):** -/
theorem quotient_symmetry_safety_iff {S : Type u} (ts : TransitionSystem S) (canon : S → S)
    (P : S → Prop)
    (hLift : ∀ s t s', canon s = canon t → ts.step s s' →
      ∃ t', ts.step t t' ∧ canon t' = canon s')
    (hInv : ∀ s, P s ↔ P (canon s)) :
    SafetyInvariant ts P ↔ SafetyInvariant (quotientTS ts canon) P :=
  bisim_safety_iff (quotient_bisim ts canon hLift) P P (fun s _c hEq => hEq ▸ hInv s)

/-- **Symmetry Quotient Soundness for Anti-Softlock (`AG (!Ended → EF Goal)`):** -/
theorem quotient_symmetry_noSoftlock_iff {S : Type u} (ts : TransitionSystem S) (canon : S → S)
    (Ended Goal : S → Prop)
    (hLift : ∀ s t s', canon s = canon t → ts.step s s' →
      ∃ t', ts.step t t' ∧ canon t' = canon s')
    (hEnd : ∀ s, Ended s ↔ Ended (canon s))
    (hGoal : ∀ s, Goal s ↔ Goal (canon s)) :
    NoSoftlock ts Ended Goal ↔ NoSoftlock (quotientTS ts canon) Ended Goal :=
  bisim_noSoftlock_iff (quotient_bisim ts canon hLift) Ended Goal Ended Goal
    (fun s _c hEq => hEq ▸ hEnd s)
    (fun s _c hEq => hEq ▸ hGoal s)

end JaquayMetatheory.Reduction
