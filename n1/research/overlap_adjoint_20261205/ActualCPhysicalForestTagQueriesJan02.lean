import ActualOldNativeRawLocalTreeReplicaOne432
import ActualOldNativeAuxForestMaskUnified432
import ActualCReversePhysicalSeedQueriesJan02

/-! Source-only literal forest tag locality for the complete actual
fine-link remote freeze roster. Original raw-local routes are entirely
inside their own centered cell; a potential tree bit is determined by
that cell's actual FrameOrder tag, not every global tag or new field.
Original rooted predictor site/bond tag stencils remain separate.
-/
noncomputable section
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualReplicaParent851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable (step : ActualOrdinaryHistoryStep) (hn : N.val=step.L*M.val)

/-- The apparent all-site `exists route containing e` is actually a
cylinder of the original one physical parent FrameOrder: if a route
contains e, both physical endpoint parents equal that route's parent.
Use the exact canonical raw route definition in both directions. -/
theorem actualCPhysicalTreeTagLocal (tag tag' : Site M.val→FrameOrder)
    (e : Link N.val)
    (ht : tag (physicalParent (m:=M.val) step.L e.1)=
      tag' (physicalParent (m:=M.val) step.L e.1)) :
    actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e =
      actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag' e := by
  classical
  unfold actualOldNativeRawLocalTreeMask432
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨x,hx⟩
    have hp:physicalParent (m:=M.val) step.L e.1=physicalParent step.L x :=
      (actualOldRawLocalCenteredTreeReadInternal432 step hn tag x e hx).1
    have htag:tag (physicalParent (m:=M.val) step.L x)=tag' (physicalParent (m:=M.val) step.L x):=by
      simpa [←hp] using ht
    refine ⟨x,?_⟩
    have hr:actualOldNativeRawLocalTreeRoute432 step.L tag x=
        actualOldNativeRawLocalTreeRoute432 step.L tag' x := by
      unfold actualOldNativeRawLocalTreeRoute432
      rw [htag]
    exact hr ▸ hx
  · rintro ⟨x,hx⟩
    have hp:physicalParent (m:=M.val) step.L e.1=physicalParent step.L x :=
      (actualOldRawLocalCenteredTreeReadInternal432 step hn tag' x e hx).1
    have htag:tag (physicalParent (m:=M.val) step.L x)=tag' (physicalParent (m:=M.val) step.L x):=by
      simpa [←hp] using ht
    refine ⟨x,?_⟩
    have hr:actualOldNativeRawLocalTreeRoute432 step.L tag x=
        actualOldNativeRawLocalTreeRoute432 step.L tag' x := by
      unfold actualOldNativeRawLocalTreeRoute432
      rw [htag]
    exact hr.symm ▸ hx

/-- True crossing fine links cannot be original tree edges on the
admitted coarse period, so no FrameOrder bit is needed for them.
All remaining tested links keep their original one parent site tag. -/
def actualCPhysicalTreeTagReads (Ftest : Finset (Link N.val)) : Finset (Site M.val) := by
  classical
  exact (Ftest.filter (fun e=>¬crosses step.L e.1 e.2)).image
    (fun e=>physicalParent (m:=M.val) step.L e.1)

theorem actualCPhysicalTreeTagReadsAgreement (hM : 1<M.val)
    (Ftest : Finset (Link N.val)) (tag tag' : Site M.val→FrameOrder)
    (h : ∀x∈actualCPhysicalTreeTagReads (M:=M) step Ftest,tag x=tag' x) :
    ∀e∈Ftest,actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e =
      actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag' e := by
  classical
  intro e he
  by_cases hc : crosses step.L e.1 e.2
  · cases ht : actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag e
    · cases ht' : actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag' e
      · rfl
      · exact (actualOldRawLocalTreeMaskNoCross432 step hn hM tag' e ht' hc).elim
    · exact (actualOldRawLocalTreeMaskNoCross432 step hn hM tag e ht hc).elim
  · apply actualCPhysicalTreeTagLocal step hn tag tag' e
    apply h
    exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hc⟩,rfl⟩

/-- The original installed forest mask agrees with its literal local
root routes. Thus this exact tag read theorem applies to that very
same original Aσ forest, not an independently chosen auxiliary tree. -/
theorem actualCPhysicalInstalledTreeTagReadsAgreement (hM : 1<M.val)
    (Ftest : Finset (Link N.val)) (tag tag' : Site M.val→FrameOrder)
    (h : ∀x∈actualCPhysicalTreeTagReads (M:=M) step Ftest,tag x=tag' x) :
    ∀e∈Ftest,actualOldOrdinaryForestTreeMask432
      (actualOldNativeAuxiliaryForest432 step.L step.hL hn tag) e=
      actualOldOrdinaryForestTreeMask432
        (actualOldNativeAuxiliaryForest432 step.L step.hL hn tag') e := by
  intro e he
  rw [actualOldNativeAuxForestMaskSameRoot432,actualOldNativeAuxForestMaskSameRoot432]
  exact actualCPhysicalTreeTagReadsAgreement step hn hM Ftest tag tag' h e he

end Step17Source.Occupied.ExplicitRawC234Jan02
