import ActualOldLocalChosenAnchorClosure432
import ActualOldReverseRawTaggedPredictor432

/-! Literal original H1 site key from actual nearby chosen seed. Transported
corner may be outside H2, but its seed still joins full component C. Actual
raw failure branch likelihood nonzero forces this very axial tag eligible. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open NativeSchwartz ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851
  ActualInnerOwnerRefinement851 ActualSeedOwnerCardinality851 XuGap.MagneticGrid
  ActualFiniteSU2OverlapU01
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset (NativeSite m))(r:ℝ)(A:ActualInnerComponent sites r)
variable (C:originalFullSeedComponent851 sites r)

theorem actualOldLocalH1OwnSite432(hr:0≤r)(hA:A∈actualInnerOwnersOfFull sites r C)
    (x:NativeSite m)(y:Site m)(hx:actualInnerMask sites r A x=true)
    (s:Seed)(z:NativeSite m)(hz:z∈sites s)(hy:dist (toNativeSite y) z≤r)
    (hxy:dist x (toNativeSite y)≤497*r):
    (toNativeSite y,none)∈generatedLikelihoodRows sites r C actualOldReverseLikelihoodAnchors432:=by
  classical
  obtain ⟨v,hv,w,hw,hxw⟩:=(actualInnerMaskMem sites r A x).mp hx
  have hvC:originalFullSeedOwner851 sites r v=C:=by
    apply (nativeOwnerMembership sites r C v).mp
    have hm:v∈actualInnerSeeds sites r A:=by simp [actualInnerSeeds,hv]
    rw [←actualInnerFiberInFull sites r hr C A hA] at hm
    exact (Finset.mem_filter.mp hm).1
  have hd:dist w z≤500*r:=by
    linarith [dist_triangle w x z,dist_triangle x (toNativeSite y) z,dist_comm w x]
  have hjoin:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r v:=by
    by_cases he:s=v
    · rw [he]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      have h1:z∈originalFullSeedHalo851 sites r s:=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,by simp;positivity⟩
      have h2:z∈originalFullSeedHalo851 sites r v:=by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,hw,by rw [dist_comm];exact hd⟩
      exact ⟨he,fun h=>(Finset.disjoint_left.mp h) h1 h2⟩
  unfold generatedLikelihoodRows
  apply (originalFullMandatoryQueryMem851 sites r _ _ _ _).mpr
  exact ⟨s,hjoin.trans hvC,toNativeSite y,by simp [actualOldReverseLikelihoodAnchors432],
    z,hz,by simpa [OriginalShortMandatoryKind851.radius] using hy⟩

variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {J:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) J)

theorem actualOldRawH1NonzeroEligible432(U:Config n)(a:Site m→TagA)(b:Link m→TagB)(y:Site m)
    (hN:rawReverseLikelihood432 G U a b (toNativeSite y,none)≠0)
    (hFail:¬rawSiteOK432 G U y):
    rawSiteEligible432 G U y (a y):=by
  by_contra h
  apply hN
  simp [rawReverseLikelihood432,actualOldReverseLikelihoodValue432,
    actualOldLikelihoodStoredSite_fromNative432,actualOldSiteRelativeLikelihood432,
    actualOldSiteBranchWeight432,hFail,h]

end
end XuGap.ActualOldReverseRawTaggedPredictor432
