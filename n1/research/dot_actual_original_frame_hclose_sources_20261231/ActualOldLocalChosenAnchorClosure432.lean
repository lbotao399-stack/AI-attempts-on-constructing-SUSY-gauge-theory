import OriginalActualInnerOwnerRefinement851
import OriginalActualGeneratedSeedGeometry851
import OriginalActualGeneratedOwnerModulus851

/-! Actual original local chosen seed closure and mandatory query from the same
inner owner. A signed oriented row anchor within H2 is not itself a chosen
seed. Nearby chosen physical fine/noise anchors join its actual 20r component;
the exact enclosing full owner is retained. Source-only. -/
namespace XuGap.ActualInnerOwnerRefinement851
open NativeSchwartz ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851 ActualSeedOwnerCardinality851
noncomputable section
variable {X Seed Label:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed][Fintype Label]
variable (sites:Seed→Finset X)(r:ℝ)(A:ActualInnerComponent sites r)

theorem actualOldChosenAnchorNearInner432(hr:0≤r)(x z:X)(s:Seed)
    (hx:actualInnerMask sites r A x=true)(hz:z∈sites s)(hd:dist x z≤18*r):
    actualInnerOwner sites r s=A:=by
  obtain ⟨v,hv,y,hy,hxy⟩:=(actualInnerMaskMem sites r A x).mp hx
  have he:actualInnerOwner sites r v=actualInnerOwner sites r s:=by
    by_cases h:v=s
    · rw [h]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      exact ⟨h,y,hy,z,hz,by linarith [dist_triangle y x z,dist_comm y x]⟩
  exact he.symm.trans hv

theorem actualOldChosenAnchorInnerMask432(hr:0≤r)(x z:X)(s:Seed)
    (hx:actualInnerMask sites r A x=true)(hz:z∈sites s)(hd:dist x z≤18*r):
    actualInnerMask sites r A z=true:=by
  apply (actualInnerMaskMem sites r A z).mpr
  exact ⟨s,actualOldChosenAnchorNearInner432 sites r A hr x z s hx hz hd,z,hz,by simp; positivity⟩

theorem actualOldInnerNearbyMandatory432(hr:0≤r)(C:originalFullSeedComponent851 sites r)
    (hA:A∈actualInnerOwnersOfFull sites r C)
    (x z:X)(hx:actualInnerMask sites r A x=true)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)(l:Label)(hz:z∈anchors l)
    (hd:dist z x≤(kind l).radius*r-2*r):
    l∈originalFullMandatoryQueries851 sites r kind anchors C:=by
  obtain ⟨s,hs,y,hy,hxy⟩:=(actualInnerMaskMem sites r A x).mp hx
  have hs':s∈nativeOwnerSeeds sites r C:=by
    have hmem:s∈actualInnerSeeds sites r A:=by simp [actualInnerSeeds,hs]
    rw [←actualInnerFiberInFull sites r hr C A hA] at hmem
    exact (Finset.mem_filter.mp hmem).1
  apply (originalFullMandatoryQueryMem851 sites r kind anchors C l).mpr
  exact ⟨s,(nativeOwnerMembership sites r C s).mp hs',z,hz,y,hy,by
    linarith [dist_triangle z x y]⟩

end
end XuGap.ActualInnerOwnerRefinement851
