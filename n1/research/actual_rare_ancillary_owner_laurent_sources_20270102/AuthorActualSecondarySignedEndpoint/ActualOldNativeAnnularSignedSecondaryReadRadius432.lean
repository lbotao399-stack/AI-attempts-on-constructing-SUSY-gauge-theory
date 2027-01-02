import ActualOldNativeAnnularSignedReadRestriction432
import ActualOldNativeAnnularSecondaryReadSet432
import ActualOldNativeSignedStoredPredecessorRadiusCore432
import ActualOldNativeAffineSignedCenteredParent432
import ActualOldNativeWeakPhysicalGeometry432
/-! Actual signed fine secondary read support, with literal negative
stored predecessor, before period and without a global direction cap. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeGroupedPathPrice851
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualReplicaPlaquette851
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite N.val):=nativeCoarseMetric N.val
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val

/-- Physical read support of the true signed fine secondary row:
the signed site isometry preserves fine path radius, with only
the actual negative stored predecessor adding one fine step.
Then transfer once through the actual centered parent. -/
theorem actualOldNativeAnnularSignedSecondaryReadRadius432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)(h:ActualOldNativeAffineChannel432)
    (x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(R:ℕ)(e0:Link N.val)
    (he0:e0∈actualOldNativeAnnularPhysicalReadSet432 h (actualOldNativeAnnularSecondaryReadSet432 x R)):
    dist (toNativeSite (actualOldNativeAffineSignedSite432 h (physicalParent (m:=M.val) step.L x)))
      (nativeCenteredParent (m:=M.val) step.L e0.1)≤(((R+5)/step.L+1:ℕ):ℝ):=by
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp he0
  let e0:=actualOldNativeAffineSignedStored432 h e
  have h0:=actualOldNativeAnnularSecondaryReadRadius432 x R e he
  have h1:= (actualOldNativeAffineSignedSupDistLe432 h x e.1).trans h0
  have h2:=actualOldNativeSignedStoredPredecessorRadius432 (M:=N) h e
  have hreach:nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h x)) (toNativeSite e0.1)≤R+5:=by
    exact (actualOldNativeWeakSupTriangle432 _ _ _).trans (by simpa [e0] using add_le_add h1 h2)
  have hpar:=actualOldNativeWeakCenteredParentDist432 step hNM (R+5)
    (actualOldNativeAffineSignedSite432 h x) e0.1 hreach
  have hpa(z:XuGap.ActualFiniteSU2OverlapU01.Site N.val):toNativeSite (physicalParent (m:=M.val) step.L z)=nativeCenteredParent step.L z:=by
    funext j;exact fromNativeSiteCoord _ j
  rw [←actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM h x]
  simp only [hpa]
  change (nativeSupDist _ _:ℝ)≤(((R+5)/step.L+1:ℕ):ℝ)
  exact_mod_cast hpar
end Step17Source.Occupied.Marked
end
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularSignedSecondaryReadRadius432
