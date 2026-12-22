import JaquayMetatheory.Temporal

namespace JaquayMetatheory.Composition

open JaquayMetatheory.Temporal

/-!
# Compositional Assume-Guarantee Soundness for Acyclic Zone Chains (Lean 4)

Formalizes the exact compositional zone-stitching semantics used by `jaquay check-zones`
(`crates/jaquay-checker/src/compose.rs`) and proves:
1. Reachability decomposition (`stitch_reachable_inl`, `stitch_reachable_inr`)
2. Global compositional safety (`compositional_safety`)
3. Global compositional anti-softlock (`compositional_noSoftlock`)
4. 3-Act chain composition (`compositional_chain3_noSoftlock`)

All proofs hold without multiplying state spaces `S1 × S2`: verifying `A` in `O(|S1|)`
and `B` from all states satisfying `B.init` (`assumes_on_entry`) in `O(|S2|)` plus
discharging `∀ a, Reachable A a → exitA a → B.init (bridge a)` yields global safety
and global anti-softlock across the stitched system `S1 ⊕ S2`.
-/

/-- Acyclic stitched transition system `A ▷ B` across an act/zone boundary (`exitA` via `bridge`). -/
def stitch {S1 S2 : Type u}
    (A : TransitionSystem S1)
    (B : TransitionSystem S2)
    (exitA : S1 → Prop)
    (bridge : S1 → S2) : TransitionSystem (S1 ⊕ S2) where
  init := fun s =>
    match s with
    | Sum.inl a => A.init a
    | Sum.inr _ => False
  step := fun u v =>
    match u, v with
    | Sum.inl a, Sum.inl a' => A.step a a'
    | Sum.inl a, Sum.inr b => exitA a ∧ b = bridge a
    | Sum.inr b, Sum.inr b' => B.step b b'
    | Sum.inr _, Sum.inl _ => False

/-- Reachability inside `stitch A B` decomposes cleanly into `Reachable A` and `Reachable B`
    whenever every reachable exit state of `A` satisfies `B.init` (the assume-guarantee link). -/
theorem stitch_reachable_decomp {S1 S2 : Type u}
    (A : TransitionSystem S1) (B : TransitionSystem S2)
    (exitA : S1 → Prop) (bridge : S1 → S2)
    (hLink : ∀ a, Reachable A a → exitA a → B.init (bridge a)) :
    ∀ s, Reachable (stitch A B exitA bridge) s →
      match s with
      | Sum.inl a => Reachable A a
      | Sum.inr b => Reachable B b := by
  intro s hReach
  induction hReach with
  | init hi =>
    rename_i s0
    cases s0 with
    | inl a => exact Reachable.init hi
    | inr b => exact False.elim hi
  | step hPrev hst ih =>
    rename_i u v
    cases u with
    | inl a =>
      cases v with
      | inl a' => exact Reachable.step ih hst
      | inr b =>
        rcases hst with ⟨hExit, rfl⟩
        exact Reachable.init (hLink a ih hExit)
    | inr b =>
      cases v with
      | inl _ => exact False.elim hst
      | inr b' => exact Reachable.step ih hst

theorem stitch_reachable_inl {S1 S2 : Type u}
    (A : TransitionSystem S1) (B : TransitionSystem S2)
    (exitA : S1 → Prop) (bridge : S1 → S2)
    (hLink : ∀ a, Reachable A a → exitA a → B.init (bridge a))
    {a : S1} (h : Reachable (stitch A B exitA bridge) (Sum.inl a)) :
    Reachable A a :=
  stitch_reachable_decomp A B exitA bridge hLink (Sum.inl a) h

theorem stitch_reachable_inr {S1 S2 : Type u}
    (A : TransitionSystem S1) (B : TransitionSystem S2)
    (exitA : S1 → Prop) (bridge : S1 → S2)
    (hLink : ∀ a, Reachable A a → exitA a → B.init (bridge a))
    {b : S2} (h : Reachable (stitch A B exitA bridge) (Sum.inr b)) :
    Reachable B b :=
  stitch_reachable_decomp A B exitA bridge hLink (Sum.inr b) h

/-- **Compositional Safety Soundness:**
    Per-zone safety invariants + discharged assume-guarantee link imply global safety
    over the stitched multi-zone system. -/
theorem compositional_safety {S1 S2 : Type u}
    (A : TransitionSystem S1) (B : TransitionSystem S2)
    (exitA : S1 → Prop) (bridge : S1 → S2)
    (invA : S1 → Prop) (invB : S2 → Prop)
    (hSafeA : SafetyInvariant A invA)
    (hSafeB : SafetyInvariant B invB)
    (hLink : ∀ a, Reachable A a → exitA a → B.init (bridge a)) :
    SafetyInvariant (stitch A B exitA bridge) (Sum.elim invA invB) := by
  intro s hReach
  have hDec := stitch_reachable_decomp A B exitA bridge hLink s hReach
  cases s with
  | inl a => exact hSafeA a hDec
  | inr b => exact hSafeB b hDec

/-- Lifting `CanReach B Q` into `stitch A B` on the `Sum.inr` side. -/
theorem canReach_stitch_inr {S1 S2 : Type u}
    (A : TransitionSystem S1) (B : TransitionSystem S2)
    (exitA : S1 → Prop) (bridge : S1 → S2)
    (Q : S2 → Prop) {b : S2}
    (h : CanReach B Q b) :
    CanReach (stitch A B exitA bridge) (Sum.elim (fun _ => False) Q) (Sum.inr b) := by
  induction h with
  | here hq => exact CanReach.here hq
  | @step b1 b2 hst _ ih =>
    have hStep : (stitch A B exitA bridge).step (Sum.inr b1) (Sum.inr b2) := hst
    exact CanReach.step hStep ih

/-- Lifting `CanReach A exitA` across the boundary bridge into `CanReach (stitch A B) goalB`. -/
theorem canReach_stitch_from_inl {S1 S2 : Type u}
    (A : TransitionSystem S1) (B : TransitionSystem S2)
    (exitA : S1 → Prop) (bridge : S1 → S2)
    (goalB : S2 → Prop)
    (hAfterBridge : ∀ a, Reachable A a → exitA a → CanReach B goalB (bridge a))
    {a : S1} (hReachA : Reachable A a) (hToExit : CanReach A exitA a) :
    CanReach (stitch A B exitA bridge) (Sum.elim (fun _ => False) goalB) (Sum.inl a) := by
  induction hToExit with
  | here hExit =>
    rename_i a0
    have hStep : (stitch A B exitA bridge).step (Sum.inl a0) (Sum.inr (bridge a0)) :=
      ⟨hExit, rfl⟩
    exact CanReach.step hStep
      (canReach_stitch_inr A B exitA bridge goalB (hAfterBridge a0 hReachA hExit))
  | @step a1 a2 hst _ ih =>
    have hStep : (stitch A B exitA bridge).step (Sum.inl a1) (Sum.inl a2) := hst
    exact CanReach.step hStep (ih (Reachable.step hReachA hst))

/-- **Compositional Anti-Softlock Soundness (`AG (!Ended → EF Goal)`):**
    If every reachable state in Zone `A` can reach `exitA`, every reachable `exitA` bridges into
    `B.init` (`assumes_on_entry(B)`), and Zone `B` is softlock-free from every `B.init` state
    (and entry states of `B` are not already ended without satisfying `goalB`), then the entire
    stitched system `A ▷ B` is globally softlock-free. -/
theorem compositional_noSoftlock {S1 S2 : Type u}
    (A : TransitionSystem S1) (B : TransitionSystem S2)
    (exitA : S1 → Prop) (bridge : S1 → S2)
    (endedB goalB : S2 → Prop)
    (hExitA : ∀ a, Reachable A a → CanReach A exitA a)
    (hLink : ∀ a, Reachable A a → exitA a → B.init (bridge a))
    (hBridgeGoalOrLive : ∀ b, B.init b → endedB b → goalB b)
    (hNoSoftlockB : NoSoftlock B endedB goalB) :
    NoSoftlock (stitch A B exitA bridge)
      (Sum.elim (fun _ => False) endedB)
      (Sum.elim (fun _ => False) goalB) := by
  intro s hReach hNotEnd
  have hDec := stitch_reachable_decomp A B exitA bridge hLink s hReach
  cases s with
  | inl a =>
    apply canReach_stitch_from_inl A B exitA bridge goalB _ hDec (hExitA a hDec)
    intro aExit hReachExit hIsExit
    have hInitB : B.init (bridge aExit) := hLink aExit hReachExit hIsExit
    by_cases hEnd : endedB (bridge aExit)
    · exact CanReach.here (hBridgeGoalOrLive (bridge aExit) hInitB hEnd)
    · exact hNoSoftlockB (bridge aExit) (Reachable.init hInitB) hEnd
  | inr b =>
    exact canReach_stitch_inr A B exitA bridge goalB (hNoSoftlockB b hDec hNotEnd)

/-- **3-Act Chain Compositional Anti-Softlock Soundness (`A ▷ (B ▷ C)`):**
    Applies `compositional_noSoftlock` inductively to prove a 3-zone chain is globally
    softlock-free from per-zone obligations alone. -/
theorem compositional_chain3_noSoftlock {S1 S2 S3 : Type u}
    (A : TransitionSystem S1) (B : TransitionSystem S2) (C : TransitionSystem S3)
    (exitA : S1 → Prop) (bridgeAB : S1 → S2)
    (exitB : S2 → Prop) (bridgeBC : S2 → S3)
    (endedC goalC : S3 → Prop)
    (hExitA : ∀ a, Reachable A a → CanReach A exitA a)
    (hLinkAB : ∀ a, Reachable A a → exitA a → B.init (bridgeAB a))
    (hExitB : ∀ b, Reachable B b → CanReach B exitB b)
    (hLinkBC : ∀ b, Reachable B b → exitB b → C.init (bridgeBC b))
    (hBridgeC : ∀ c, C.init c → endedC c → goalC c)
    (hNoSoftlockC : NoSoftlock C endedC goalC) :
    NoSoftlock
      (stitch A (stitch B C exitB bridgeBC) exitA (fun a => Sum.inl (bridgeAB a)))
      (Sum.elim (fun _ => False) (Sum.elim (fun _ => False) endedC))
      (Sum.elim (fun _ => False) (Sum.elim (fun _ => False) goalC)) := by
  have hBC : NoSoftlock (stitch B C exitB bridgeBC)
      (Sum.elim (fun _ => False) endedC)
      (Sum.elim (fun _ => False) goalC) :=
    compositional_noSoftlock B C exitB bridgeBC endedC goalC hExitB hLinkBC hBridgeC hNoSoftlockC
  apply compositional_noSoftlock A (stitch B C exitB bridgeBC) exitA (fun a => Sum.inl (bridgeAB a))
    (Sum.elim (fun _ => False) endedC)
    (Sum.elim (fun _ => False) goalC)
    hExitA
  · intro a hReach hEx
    exact hLinkAB a hReach hEx
  · intro bc _ hEnd
    cases bc with
    | inl _ => exact False.elim hEnd
    | inr c =>
      -- `stitch B C` has `init (Sum.inr c) = False`, impossible
      exact False.elim (by assumption)
  · exact hBC

end JaquayMetatheory.Composition
