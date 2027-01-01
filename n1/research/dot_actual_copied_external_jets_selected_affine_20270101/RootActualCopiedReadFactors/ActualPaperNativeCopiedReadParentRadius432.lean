import ActualPaperNativeCopiedReadMembership432
import ActualOldNativeWeakPhysicalGeometry432

/-! The actual filtered coarse factor support remains in the coarse
centered-parent ball. The bound is in coarse units, including the
stored negative predecessor of the original signed path. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeGroupedPathPrice851
 XuGap.ActualReplicaParent851 XuGap.ActualReplicaPlaquette851
 XuGap.ActualRepairPathCompatibility851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualPaperCopiedReadParentRadius432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(p:List Step)(f:Link M.val × Bool)
    (hf:f∈actualPaperCopiedReadFactors432 step.L x p):
    nativeSupDist (nativeCenteredParent (m:=M.val) step.L x)
      (toNativeSite f.1.1)≤p.length/step.L+1:=by
  obtain ⟨e,he,hcross,hf'⟩:=actualPaperCopiedReadFactorsMember432 step.L x p f hf
  have h:=actualOldNativeWeakCenteredParentDist432 step hNM p.length x e.1
    (actualOldNativeWeakReadRadius432 x p e he)
  rw [hf']
  change nativeSupDist (nativeCenteredParent (m:=M.val) step.L x)
    (toNativeSite (physicalParent (m:=M.val) step.L e.1))≤_
  have hh:toNativeSite (physicalParent (m:=M.val) step.L e.1)=
      nativeCenteredParent step.L e.1:=by
    funext i
    exact fromNativeSiteCoord _ i
  rw [hh]
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperCopiedReadParentRadius432
