import ActualOldNativePatchAllRouteLength432
import ActualOldNativeRawSharedSiteGeometry432
import ActualProtectedRecordCompleteReadCore432

/-! Every positive edge between two actual literal T0 patch
members enters its original all-order pair-path read set.
This is the exact numerical footprint used by copied Q/DQ;
no extra test or primitive is registered. Source candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators
noncomputable section

theorem actualRegularOrderedUnitRouteJan02(o:FrameOrder)(a:Fin 4):
    actualOrderedLiftRoute o (actualOldRawPatchUnit432 a)=[Sum.inl a]:=by
  classical
  have hl:(actualOrderedLiftRoute o (actualOldRawPatchUnit432 a)).length=1:=by
    rw [actualOldNativeOrderedLiftLength432]
    simp [actualOldRawPatchUnit432]
  have hn:=actualOrderedLiftNet o (actualOldRawPatchUnit432 a) a
  cases hp:actualOrderedLiftRoute o (actualOldRawPatchUnit432 a) with
  | nil=>simp [hp] at hl
  | cons s p=>
    have hp0:p=[]:=by
      rw [hp,List.length_cons] at hl
      exact List.length_eq_zero.mp (by omega)
    subst p
    rw [hp] at hn
    cases s with
    | inl j=>
      have he:j=a:=by
        by_contra h
        simp [signedNet,actualOldRawPatchUnit432,h] at hn
      subst j
      rfl
    | inr j=>
      by_cases h:j=a
      · subst j
        simp [signedNet,actualOldRawPatchUnit432] at hn
      · simp [signedNet,actualOldRawPatchUnit432,h] at hn

variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]
theorem actualRegularPairPositivePatchEdgeReadJan02(root:Site n)(lift:I→LiftVector)
    (u v:I)(a:Fin 4)(o:FrameOrder)
    (he:lift v-lift u=actualOldRawPatchUnit432 a):
    (endSigned root (canonicalRoute (lift u)),a)∈actualFrameAllOrderTestReads root lift:=by
  apply actualAllOrderPairLinkMem root lift u v o
  rw [he,actualRegularOrderedUnitRouteJan02]
  simp [actualRouteReads]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualRegularPairPositivePatchEdgeReadJan02
