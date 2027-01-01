import ActualPaperNativeCopiedReadFactors432
import ActualOldNativeDescriptorGaugeScaledJet432
/-! Exact actual root filtered coarse-word result enters the same
Step05 descriptor adjoint jet. No fine inactive copied link is
differentiated: whole original centered replica transport equals
the retained coarse read list for every external physical V.
This is external-only, not a deletion of independently marked inner
fine b occurrences in DF/DQ. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualReplicaPlaquette851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldNativeCopiedDescriptorGaugeEntry432(L:ℕ)(V:Config m)(x:Site n)(p:List Step)
    (c d:Fin 3)(a:ActualFrameInput m):
    gaugeTransportEntry (centeredReplica L (actualOldPhysicalInsertedField432 V a)) x p c d=
      actualOldNativeDescriptorGaugeEntry432 V (actualPaperCopiedReadFactors432 L x p) c d a:=by
  unfold gaugeTransportEntry actualOldNativeDescriptorGaugeEntry432
  rw [adjColor_eq_colorCoeff,rawTopNativeInsertedWordMatrixGroup432,
    actualPaperCopiedReadFactorsWord432]
  rfl

theorem actualOldNativeCopiedDescriptorGaugeJet432(K:ℕ):
    ∃C D:ℝ,1≤C∧1≤D∧∀(n m:ℕ)[NeZero n][NeZero m],
      ∀(L:ℕ)(V:Config m)(x:Site n)(p:List Step)(c d:Fin 3)(t:ℝ),0<t→
      ContDiff ℝ ⊤ (fun a:ActualFrameInput m=>gaugeTransportEntry
        (centeredReplica L (actualOldPhysicalInsertedField432 V (t•a))) x p c d)∧
      ∀k:ℕ,k≤K→
      ‖iteratedFDeriv ℝ k (fun a:ActualFrameInput m=>gaugeTransportEntry
        (centeredReplica L (actualOldPhysicalInsertedField432 V (t•a))) x p c d) 0‖≤
        C*(3*((actualPaperReplicaPathCrossingReads432 L x p:ℝ)+1)*D*t)^k:=by
  obtain ⟨C,D,hC,hD,hjet⟩:=actualOldNativeDescriptorGaugeScaledJet432 K
  refine ⟨C,D,hC,hD,?_⟩
  intro n m _ _ L V x p c d t ht
  have he:(fun a:ActualFrameInput m=>gaugeTransportEntry
      (centeredReplica L (actualOldPhysicalInsertedField432 V (t•a))) x p c d)=
      (fun a=>actualOldNativeDescriptorGaugeEntry432 V (actualPaperCopiedReadFactors432 L x p) c d (t•a)):=by
    funext a;exact actualOldNativeCopiedDescriptorGaugeEntry432 L V x p c d (t•a)
  rw [he,←actualPaperCopiedReadFactorsLength432 (m:=m)]
  exact hjet m V _ c d t ht

theorem actualOldNativeCopiedMixedGaugeJet432(K:ℕ):
    ∃C D:ℝ,1≤C∧1≤D∧∀(n m:ℕ)[NeZero n][NeZero m],
      ∀(L:ℕ)(hL:0<L)(hn:n=L*m)(V:Config m)(x:Site n)(z:LiftVector)(c d:Fin 3)(t:ℝ),
      0<t→
      let p:=canonicalRoute (registeredMixedDisplacement L
        (actualCenteredMidResidue L (registeredResidue L hL x)) z)
      ContDiff ℝ ⊤ (fun a:ActualFrameInput m=>gaugeTransportEntry
        (centeredReplica L (actualOldPhysicalInsertedField432 V (t•a))) x p c d)∧
      ∀k:ℕ,k≤K→
      ‖iteratedFDeriv ℝ k (fun a:ActualFrameInput m=>gaugeTransportEntry
        (centeredReplica L (actualOldPhysicalInsertedField432 V (t•a))) x p c d) 0‖≤
        C*(3*((((∑i,(z i).natAbs):ℕ):ℝ)+5)*D*t)^k:=by
  obtain ⟨C,D,hC,hD,hjet⟩:=actualOldNativeCopiedDescriptorGaugeJet432 K
  refine ⟨C,D,hC,hD,?_⟩
  intro n m _ _ L hL hn V x z c d t ht p
  have h:=hjet n m L V x p c d t ht
  refine ⟨h.1,?_⟩
  intro k hk
  have hc:actualPaperReplicaPathCrossingReads432 L x p≤(∑i,(z i).natAbs)+4:=by
    dsimp [p]
    rw [actualPaperReplicaMixedCanonicalReadCount432]
    exact actualPaperPhysicalMixedCanonicalCrossingCountBound432 L hL hn x z
  have hc':(actualPaperReplicaPathCrossingReads432 L x p:ℝ)+1≤
      (((∑i,(z i).natAbs):ℕ):ℝ)+5:=by exact_mod_cast (show actualPaperReplicaPathCrossingReads432 L x p+1≤(∑i,(z i).natAbs)+5 by omega)
  have hmul:3*((actualPaperReplicaPathCrossingReads432 L x p:ℝ)+1)*D*t≤
      3*((((∑i,(z i).natAbs):ℕ):ℝ)+5)*D*t:=by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (by norm_num)) (by linarith)) ht.le
  exact (h.2 k hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmul k) (by linarith))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedDescriptorGaugeEntry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedDescriptorGaugeJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCopiedMixedGaugeJet432
