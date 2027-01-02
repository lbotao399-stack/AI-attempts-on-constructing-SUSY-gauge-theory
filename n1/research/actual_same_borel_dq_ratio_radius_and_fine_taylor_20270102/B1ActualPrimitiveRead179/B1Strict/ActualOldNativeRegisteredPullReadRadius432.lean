import ActualOldNativeRegisteredPullValueLocal432
import ActualOldNativeRegisteredValueReadRadius432
import ActualOldNativeSignedCopiedParentReadRadius432
import ActualOldNativeGoodCarryCandidateReach432
import ActualOldNativeAllChannelAnchorInject432
/-! Actual all-H held pull primitive field radius. Full true mixed/noise
transport path, every geometric carry candidate and all of its local
retained/secondary curvature reads. No numerical nonzero inference. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualSixPhysicalRows851
noncomputable section
variable {N M:ℕ+}
local instance b1PullReadRadiusN:NeZero N.val:=⟨N.ne_zero⟩
local instance b1PullReadRadiusM:NeZero M.val:=⟨M.ne_zero⟩
local instance b1PullReadRadiusMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "H"=>ActualOldNativeAffineChannel432
local notation "IR"=>ActualOldNativeAllChannelInputRow432 N M
variable (step:ActualOrdinaryHistoryStep)

theorem actualOldNativeSignedCoarseStoredReadRadiusReal432(h:H)(x:XuGap.ActualFiniteSU2OverlapU01.Site M.val)(e:Link M.val)(D:ℝ)
    (hD:dist (toNativeSite x) (toNativeSite e.1)≤D):
    dist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedStored432 h e).1)≤D+1:=by
  have h1:dist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedSite432 h e.1))≤dist (toNativeSite x) (toNativeSite e.1):=by
    change (nativeSupDist _ _:ℝ)≤(nativeSupDist _ _:ℝ)
    exact_mod_cast actualOldNativeAffineSignedSupDistLe432 h x e.1
  exact (dist_triangle _ _ _).trans (add_le_add (h1.trans hD) (actualOldNativeSignedNoiseStoredTailNear432 h e))

theorem actualOldNativeRegisteredPullFineSignedReadRadius432(hNM:N.val=step.L*M.val)(R:ℕ)(rr:IR)(e:Link M.val)
    (he:e∈actualOldNativeCopiedSignedCoarseReadSet432 step.L rr.1 (actualOldNativeRegisteredPullFineReadSet432 step R rr.2)):
    dist (actualOldNativeAllChannelRowAnchor432 N M step.L rr) (toNativeSite e.1)≤(R+1:ℝ)/step.L+1:=by
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
  rcases rr with ⟨h,rr⟩
  rcases rr with f|q
  · exact actualOldNativeSignedCopiedStoredReadRadius432 step hNM h f.1.1 l R
      (actualOldNativeCutMixedPathReadRadius432 step R f.1.1 l hl)
  · exact False.elim (Finset.notMem_empty l hl)

theorem actualOldNativeGoodCarrySignedAnchorRadius432(hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)(R:ℕ)(rr:IR)(b:CC (RegisteredFace M.val))
    (hb:b∈actualOldNativeGoodCarryCandidates432 step R rr.2):
    dist (actualOldNativeAllChannelRowAnchor432 N M step.L rr)
      (toNativeSite (actualOldNativeAffineSignedSite432 rr.1 b.1.1))≤((R/step.L:ℕ):ℝ)+1:=by
  rcases rr with ⟨h,rr⟩
  rcases rr with f|q
  · have he:=actualOldNativeGoodCarryCandidateFineReach432 step R f b hb
    have hpa(z:XuGap.ActualFiniteSU2OverlapU01.Site N.val):toNativeSite (physicalParent (m:=M.val) step.L z)=nativeCenteredParent step.L z:=by
      funext j;exact fromNativeSiteCoord _ j
    change dist (nativeCenteredParent step.L (actualOldNativeAffineSignedSite432 h f.1.1)) _≤_
    rw [←hpa,actualOldNativeAffineSignedCenteredParent432 step.L hOdd step.hL hNM]
    have he':nativeSupDist (toNativeSite (physicalParent (m:=M.val) step.L f.1.1)) (toNativeSite b.1.1)≤R/step.L+1:=by rw [hpa];exact he
    change (nativeSupDist _ _:ℝ)≤_
    exact_mod_cast (actualOldNativeAffineSignedSupDistLe432 h (physicalParent (m:=M.val) step.L f.1.1) b.1.1).trans he'
  · have he:=actualOldNativeGoodCarryCandidateNoiseReach432 (N:=N) step R q b hb
    change (nativeSupDist _ _:ℝ)≤_
    exact_mod_cast ((actualOldNativeAffineSignedSupDistLe432 h q.1.1 b.1.1).trans he).trans (Nat.le_succ _)

theorem actualOldNativeRegisteredPullCoarseSignedReadRadius432(hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)(R:ℕ)(Ds:ℝ)(rr:IR)(e:Link M.val)
    (he:e∈(actualOldNativeRegisteredPullCoarseReadSet432 step R Ds rr.2).image (actualOldNativeAffineSignedStored432 rr.1)):
    dist (actualOldNativeAllChannelRowAnchor432 N M step.L rr) (toNativeSite e.1)≤
      ((R/step.L:ℕ):ℝ)+1+max ((R/step.L:ℕ):ℝ) Ds+2:=by
  obtain ⟨l,hl,rfl⟩:=Finset.mem_image.mp he
  rcases Finset.mem_union.mp hl with hl|hl
  · rcases rr with ⟨h,rr⟩
    rcases rr with f|q
    · exact False.elim (Finset.notMem_empty l hl)
    · have hh:=actualOldNativeCutCanonicalPathReadRadius432 (R/step.L) q.1.1 l hl
      have hr:dist (toNativeSite q.1.1) (toNativeSite l.1)≤((R/step.L:ℕ):ℝ):=by
        change (nativeSupDist _ _:ℝ)≤_;exact_mod_cast hh
      have hh':dist (toNativeSite (actualOldNativeAffineSignedSite432 h q.1.1))
        (toNativeSite (actualOldNativeAffineSignedStored432 h l).1)≤((R/step.L:ℕ):ℝ)+1:=
        actualOldNativeSignedCoarseStoredReadRadiusReal432 h q.1.1 l _ hr
      exact hh'.trans (by have hm:0≤max ((R/step.L:ℕ):ℝ) Ds:=(by positivity:(0:ℝ)≤((R/step.L:ℕ):ℝ)).trans (le_max_left _ _);linarith)
  · obtain ⟨b,hb,hl⟩:=Finset.mem_biUnion.mp hl
    have h1:=actualOldNativeGoodCarrySignedAnchorRadius432 step hNM hOdd R rr b hb
    have h2:=actualOldNativeSignedCoarseStoredReadRadiusReal432 rr.1 b.1.1 l _
      (actualOldNativeRegisteredCarryReadRadius432 step R Ds b.1 l hl)
    exact (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans (by ring_nf;exact le_rfl))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedCoarseStoredReadRadiusReal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredPullFineSignedReadRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGoodCarrySignedAnchorRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredPullCoarseSignedReadRadius432
