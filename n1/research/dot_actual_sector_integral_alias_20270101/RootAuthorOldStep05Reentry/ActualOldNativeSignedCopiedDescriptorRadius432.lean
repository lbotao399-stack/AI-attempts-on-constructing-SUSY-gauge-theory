import ActualOldNativeSignedCopiedDescriptors432
import ActualPaperNativeCopiedReadParentRadius432
import ActualOldNativeSignedParentMetric432
/-! Physical stored read support of the all-H transformed copied
descriptor list. Root coarse radius floor(path.length/L)+1 followed
by actual signed spatial isometry and at most one stored predecessor
step. Thus root-polynomial marks are normalized in the original
physical coarse V coordinates, including negative stored labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

theorem actualOldNativeSignedStoredPredecessorRadius432(h:ActualOldNativeAffineChannel432)
    (e:Link M.val):
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))
      (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤1:=by
  by_cases hh:h.2 e.2=true
  · simp [actualOldNativeAffineSignedStored432,hh,nativeSupSelf]
  · have hf:h.2 e.2=false:=Bool.eq_false_iff.mpr hh
    simpa [actualOldNativeAffineSignedStored432,hf,endSigned,stepEnd] using
      actualOldNativeWeakEndpointRadius432 (actualOldNativeAffineSignedSite432 h e.1) [.inr (h.1 e.2)]

theorem actualOldNativeSignedCopiedDescriptorParentRadius432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (h:ActualOldNativeAffineChannel432)(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(p:List Step)
    (f:Link M.val×Bool)(hf:f∈actualOldNativeSignedCopiedDescriptors432 step.L h x p):
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h (physicalParent (m:=M.val) step.L x)))
      (toNativeSite f.1.1)≤p.length/step.L+2:=by
  unfold actualOldNativeSignedCopiedDescriptors432 at hf
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hf
  let a:=physicalParent (m:=M.val) step.L x
  have ha:toNativeSite a=nativeCenteredParent step.L x:=by
    funext j
    exact fromNativeSiteCoord _ j
  have h0:nativeSupDist (toNativeSite a) (toNativeSite d.1.1)≤p.length/step.L+1:=by
    rw [ha]
    exact actualPaperCopiedReadParentRadius432 step hNM x p d hd
  have h1:nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h a))
      (toNativeSite (actualOldNativeAffineSignedSite432 h d.1.1))≤p.length/step.L+1:=
    (actualOldNativeAffineSignedSupDistLe432 h a d.1.1).trans h0
  have h2:=actualOldNativeSignedStoredPredecessorRadius432 (M:=M) h d.1
  have hh:dist (toNativeSite (actualOldNativeAffineSignedSite432 h a))
      (toNativeSite (actualOldNativeAffineSignedStored432 h d.1).1)≤
        ((p.length/step.L+1:ℕ):ℝ)+1:=by
    refine (dist_triangle _ (toNativeSite (actualOldNativeAffineSignedSite432 h d.1.1)) _).trans ?_
    apply add_le_add
    · change (nativeSupDist _ _:ℝ)≤_
      exact_mod_cast h1
    · change (nativeSupDist _ _:ℝ)≤1
      exact_mod_cast h2
  change (nativeSupDist _ _:ℝ)≤_ at hh
  change nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h a))
    (toNativeSite (actualOldNativeAffineSignedStored432 h d.1).1)≤_
  exact_mod_cast hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedStoredPredecessorRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCopiedDescriptorParentRadius432
