import JaquayMetatheory.Kernel
import JaquayMetatheory.Temporal
import JaquayMetatheory.Composition
import JaquayMetatheory.Reduction
import JaquayMetatheory.Oracle
import JaquayMetatheory.Cert

/-!
# Metatheory Axiom Audit

Prints the transitive axiom dependencies of every key theorem in
`JaquayMetatheory.Kernel` and `JaquayMetatheory.Temporal`.
Every theorem must depend ONLY on Lean's standard kernel axioms
(`propext`, `Quot.sound`, `Classical.choice`) — zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero custom/native axioms.
-/

-- Frame Preservation & BitSet64 (Hard-Core Invariant I3)
#print axioms JaquayMetatheory.Kernel.framePreserved_refl
#print axioms JaquayMetatheory.Kernel.framePreserved_applyMasked
#print axioms JaquayMetatheory.Kernel.applyMasked_outside_eq
#print axioms JaquayMetatheory.Kernel.applyMasked_inside_eq
#print axioms JaquayMetatheory.Kernel.bitsetSubset_refl
#print axioms JaquayMetatheory.Kernel.bitsetSubset_union_left
#print axioms JaquayMetatheory.Kernel.bitsetSubset_union_right
#print axioms JaquayMetatheory.Kernel.bitsetSubset_trans

-- Bounded Clamping, Checked 64-bit Arithmetic & Saturating Arithmetic (Hard-Core Invariant I2)
#print axioms JaquayMetatheory.Kernel.clampInt_in_bounds
#print axioms JaquayMetatheory.Kernel.clampInt_idempotent
#print axioms JaquayMetatheory.Kernel.checkedAddSafe_iff
#print axioms JaquayMetatheory.Kernel.checkedSubSafe_iff
#print axioms JaquayMetatheory.Kernel.checkedDivSafe_iff
#print axioms JaquayMetatheory.Kernel.checkedAddSafeBV_iff
#print axioms JaquayMetatheory.Kernel.checkedSubSafeBV_iff
#print axioms JaquayMetatheory.Kernel.checkedDivSafeBV_iff
#print axioms JaquayMetatheory.Kernel.checkedAddSafeBV_eq_not_saddOverflow
#print axioms JaquayMetatheory.Kernel.checkedSubSafeBV_eq_not_ssubOverflow
#print axioms JaquayMetatheory.Kernel.checkedAddSafeBV_exact
#print axioms JaquayMetatheory.Kernel.checkedSubSafeBV_exact
#print axioms JaquayMetatheory.Kernel.satAddBounded_in_bounds
#print axioms JaquayMetatheory.Kernel.satSubBounded_in_bounds
#print axioms JaquayMetatheory.Kernel.satAddBounded_eq_clamp
#print axioms JaquayMetatheory.Kernel.satSubBounded_eq_clamp
#print axioms JaquayMetatheory.Kernel.satAddBounded_sum_no_overflow
#print axioms JaquayMetatheory.Kernel.satSubBounded_diff_no_overflow

-- Packed 4-Slot Bounded Detour Stack (Hard-Core Invariant I4)
#print axioms JaquayMetatheory.Kernel.detour_top_after_push
#print axioms JaquayMetatheory.Kernel.detour_pop_after_push
#print axioms JaquayMetatheory.Kernel.detour_push_preserves_canonical
#print axioms JaquayMetatheory.Kernel.detour_pop_preserves_canonical
#print axioms JaquayMetatheory.Kernel.detourDepth_push
#print axioms JaquayMetatheory.Kernel.detourDepth_push_toNat
#print axioms JaquayMetatheory.Kernel.detourDepth_pop
#print axioms JaquayMetatheory.Kernel.detourDepth_pop_toNat
#print axioms JaquayMetatheory.Kernel.detourPush_full_noop
#print axioms JaquayMetatheory.Kernel.detourPush_overfull_noop
#print axioms JaquayMetatheory.Kernel.detourPop_empty_noop
#print axioms JaquayMetatheory.Kernel.detourDepth_le_four_of_canonical

-- 64-Region NavMap BFS Frontier Iteration
#print axioms JaquayMetatheory.Kernel.navFrontierStep_mono
#print axioms JaquayMetatheory.Kernel.navReachIter_mono
#print axioms JaquayMetatheory.Kernel.navReachIter_refl
#print axioms JaquayMetatheory.Kernel.navReachIter_sound
#print axioms JaquayMetatheory.Kernel.navReachIter_complete
#print axioms JaquayMetatheory.Kernel.navCanStep_path

-- Temporal, CTL, Fairness & Lasso Counterexample Soundness (Hard-Core Invariant I5)
#print axioms JaquayMetatheory.Temporal.safety_inductive
#print axioms JaquayMetatheory.Temporal.efIter_sound
#print axioms JaquayMetatheory.Temporal.efIter_complete
#print axioms JaquayMetatheory.Temporal.noSoftlock_of_efIter
#print axioms JaquayMetatheory.Temporal.counterexample_sound
#print axioms JaquayMetatheory.Temporal.ag_iff_not_ef_not
#print axioms JaquayMetatheory.Temporal.safetyInvariant_iff_ag
#print axioms JaquayMetatheory.Temporal.euIter_sound
#print axioms JaquayMetatheory.Temporal.euIter_complete
#print axioms JaquayMetatheory.Temporal.afIter_sound
#print axioms JaquayMetatheory.Temporal.eg_of_invariant_step
#print axioms JaquayMetatheory.Temporal.strongFair_implies_weakFair
#print axioms JaquayMetatheory.Temporal.Lasso.toRun_fair
#print axioms JaquayMetatheory.Temporal.fairLasso_refutes_eventually
#print axioms JaquayMetatheory.Temporal.fairLasso_refutes_leadsTo
#print axioms JaquayMetatheory.Temporal.deadlockStem_refutes_eventually
#print axioms JaquayMetatheory.Temporal.ex_ax_dual
#print axioms JaquayMetatheory.Temporal.ar_iff_not_eu_not
#print axioms JaquayMetatheory.Temporal.fairLasso_refutes_alwaysEventually
#print axioms JaquayMetatheory.Temporal.fairLasso_refutes_eventuallyAlways

-- Compositional Assume-Guarantee Zone Soundness (Stage 2)
#print axioms JaquayMetatheory.Composition.stitch_reachable_decomp
#print axioms JaquayMetatheory.Composition.compositional_safety
#print axioms JaquayMetatheory.Composition.compositional_noSoftlock
#print axioms JaquayMetatheory.Composition.compositional_chain3_noSoftlock

-- Quotient Bisimulation & Symmetry Reduction Soundness (Stage 3)
#print axioms JaquayMetatheory.Reduction.bisim_safety_iff
#print axioms JaquayMetatheory.Reduction.bisim_noSoftlock_iff
#print axioms JaquayMetatheory.Reduction.quotient_bisim
#print axioms JaquayMetatheory.Reduction.quotient_symmetry_safety_iff
#print axioms JaquayMetatheory.Reduction.quotient_symmetry_noSoftlock_iff

-- Executable Reference Oracle Bridge Theorems (Issue #20)
#print axioms JaquayMetatheory.Oracle.lfp_reaches_fixpoint
#print axioms JaquayMetatheory.Oracle.gfp_reaches_fixpoint
#print axioms JaquayMetatheory.Oracle.evalReach_iff
#print axioms JaquayMetatheory.Oracle.evalSafety_iff
#print axioms JaquayMetatheory.Oracle.evalEX_iff
#print axioms JaquayMetatheory.Oracle.evalAX_iff
#print axioms JaquayMetatheory.Oracle.evalEF_iff
#print axioms JaquayMetatheory.Oracle.evalAG_iff
#print axioms JaquayMetatheory.Oracle.evalEU_iff
#print axioms JaquayMetatheory.Oracle.evalNoSoftlock_iff
#print axioms JaquayMetatheory.Oracle.evalAF_sound
#print axioms JaquayMetatheory.Oracle.evalAU_sound
#print axioms JaquayMetatheory.Oracle.evalEG_sound
#print axioms JaquayMetatheory.Oracle.evalAF_eq_not_evalEG_not
#print axioms JaquayMetatheory.Oracle.evalAR_eq_not_evalEU_not
#print axioms JaquayMetatheory.Oracle.evalAR_iff
#print axioms JaquayMetatheory.Oracle.evalAW_eq_not_evalEU_not
#print axioms JaquayMetatheory.Oracle.checkFairLassoEventually_sound
#print axioms JaquayMetatheory.Oracle.checkFairLassoAlwaysEventually_sound
#print axioms JaquayMetatheory.Oracle.checkFairLassoEventuallyAlways_sound
#print axioms JaquayMetatheory.Oracle.checkFairLassoLeadsTo_sound
#print axioms JaquayMetatheory.Oracle.checkDeadlockStemEventually_sound
#print axioms JaquayMetatheory.Oracle.checkCompositionalSafety_sound
#print axioms JaquayMetatheory.Oracle.checkCompositionalNoSoftlock_sound
#print axioms JaquayMetatheory.Oracle.checkQuotientLift_sound
#print axioms JaquayMetatheory.Oracle.checkQuotientSafety_iff
#print axioms JaquayMetatheory.Oracle.checkQuotientNoSoftlock_iff
#print axioms JaquayMetatheory.Oracle.checkDtmcCert_sound
#print axioms JaquayMetatheory.Oracle.iterVecArr_get_eq
#print axioms JaquayMetatheory.Oracle.evalCtlVec_get
#print axioms JaquayMetatheory.Oracle.evalSafetyFast_eq
#print axioms JaquayMetatheory.Oracle.evalNoSoftlockFast_eq
#print axioms JaquayMetatheory.Oracle.checkCompositionalSafetyFast_eq
#print axioms JaquayMetatheory.Oracle.checkCompositionalNoSoftlockFast_eq

-- Proof-Carrying Verified Certificate Checker Soundness Theorems (Issue #21)
#print axioms JaquayMetatheory.Cert.checkInductive_sound
#print axioms JaquayMetatheory.Cert.checkSafetyCert_sound
#print axioms JaquayMetatheory.Cert.checkSafetyRefutationCert_sound
#print axioms JaquayMetatheory.Cert.checkNoSoftlockCert_sound
#print axioms JaquayMetatheory.Cert.checkNoSoftlockRefutationCert_sound
#print axioms JaquayMetatheory.Cert.checkDeadlockFreeCert_sound
#print axioms JaquayMetatheory.Cert.checkDeadlockFreeRefutationCert_sound
#print axioms JaquayMetatheory.Cert.checkMdpMaxUpper_sound
#print axioms JaquayMetatheory.Cert.checkMdpMaxLower_sound
#print axioms JaquayMetatheory.Cert.checkMdpMaxCert_lo_le_hi
#print axioms JaquayMetatheory.Cert.checkMdpMinUpper_sound
#print axioms JaquayMetatheory.Cert.checkMdpMinLower_sound
#print axioms JaquayMetatheory.Cert.checkMdpMinCert_lo_le_hi
#print axioms JaquayMetatheory.Cert.checkMdpSiviCert_max_sound
#print axioms JaquayMetatheory.Cert.checkMdpSiviCert_max_threshold_sound
#print axioms JaquayMetatheory.Cert.checkMdpSiviCert_min_sound
#print axioms JaquayMetatheory.Cert.checkMdpSiviCert_min_threshold_sound
#print axioms JaquayMetatheory.Cert.checkMdpSiviRefutationCert_max_sound
#print axioms JaquayMetatheory.Cert.checkMdpSiviRefutationCert_min_sound
#print axioms JaquayMetatheory.Cert.checkDeadlockStemLeadsTo_sound
#print axioms JaquayMetatheory.Cert.checkForwardCert_sound

-- Extended Kernel Primitives (Issue #22)
#print axioms JaquayMetatheory.Kernel.encodeRetAddrRaw_lt_bound
#print axioms JaquayMetatheory.Kernel.decodeRetAddr_encode_roundtrip
#print axioms JaquayMetatheory.Kernel.encodeRetAddr_decode_roundtrip
#print axioms JaquayMetatheory.Kernel.checkedMulSafe_iff
#print axioms JaquayMetatheory.Kernel.checkedAddInBounds_iff
#print axioms JaquayMetatheory.Kernel.checkedSubInBounds_iff
#print axioms JaquayMetatheory.Kernel.checkedMulInBounds_iff
#print axioms JaquayMetatheory.Kernel.checkedMulInBounds_implies_inI64
#print axioms JaquayMetatheory.Kernel.checkedDivBounded_sound
#print axioms JaquayMetatheory.Kernel.checkedRemBounded_sound
#print axioms JaquayMetatheory.Kernel.bitset256Contains_oob
#print axioms JaquayMetatheory.Kernel.bitset256FramePreserved_eq_words
#print axioms JaquayMetatheory.Kernel.bitset256FramePreserved_applyMasked
#print axioms JaquayMetatheory.Kernel.bitset256Subset_iff
#print axioms JaquayMetatheory.Kernel.ratIntervalGeVerdict_pass_sound
#print axioms JaquayMetatheory.Kernel.ratIntervalGeVerdict_fail_sound
#print axioms JaquayMetatheory.Kernel.ratIntervalLeVerdict_pass_sound
#print axioms JaquayMetatheory.Kernel.ratIntervalLeVerdict_fail_sound
