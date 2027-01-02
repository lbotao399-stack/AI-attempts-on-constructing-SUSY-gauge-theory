import OriginalActualSelectedEnergyRoster851
import OriginalActualCompulsoryOwnerFinal851
/-! Same original generated 500r component and native H200 mask. A
true typed seed touching within r of a point in H200 belongs to the
same full component and forces that point into the actual inner
union. This is the exact geometric contradiction used in annular
strong fine/noise/coarse flags, not a numerical annular estimate. -/
namespace XuGap.ActualInnerOwnerRefinement851
open NativeSchwartz ActualOwnerEnergyExponential851 ActualSelectedEnergyRoster851
  ActualInnerUnionReserve851 ActualSeedOwnerCardinality851
noncomputable section
set_option maxHeartbeats 1000000

theorem actualOldNativeH200NearSeedInner432 {X Seed:Type}[PseudoMetricSpace X][Fintype X][Fintype Seed]
    (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(o:originalFullSeedComponent851 sites r)
    (x z:X)(sq:Seed)(hz:z∈sites sq)(hx:nativeFullH200Mask sites r o x=true)
    (hd:dist x z≤r):actualInnerUnionMask sites r o x=true:=by
  classical
  have hh:∃s,originalFullSeedOwner851 sites r s=o ∧ ∃y∈sites s,dist x y≤200*r:=by
    simpa [nativeFullH200Mask,ownerH200] using hx
  obtain ⟨s,hs,y,hy,hxy⟩:=hh
  have hSame:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r sq:=by
    by_cases he:s=sq
    · rw [he]
    · apply SimpleGraph.ConnectedComponent.eq.mpr
      apply SimpleGraph.Adj.reachable
      have h1:z∈originalFullSeedHalo851 sites r s:=Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,y,hy,by linarith [dist_triangle z x y,dist_comm z x]⟩
      have h2:z∈originalFullSeedHalo851 sites r sq:=Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,z,hz,by rw [dist_self];positivity⟩
      exact ⟨he,fun hdis=>(Finset.disjoint_left.mp hdis) h1 h2⟩
  have hsq:sq∈nativeOwnerSeeds sites r o:=(nativeOwnerMembership sites r o sq).mpr (hSame.symm.trans hs)
  apply (actualInnerUnionMem sites r o x).mpr
  refine ⟨actualInnerOwner sites r sq,?_,(actualInnerMaskMem sites r _ x).mpr ⟨sq,rfl,z,hz,by linarith⟩⟩
  exact Finset.mem_image.mpr ⟨sq,hsq,rfl⟩

theorem actualOldNativeH200NearbyMandatory432 {X Seed Label:Type}
    [PseudoMetricSpace X][Fintype X][Fintype Seed][Fintype Label]
    (sites:Seed→Finset X)(r:ℝ)(o:originalFullSeedComponent851 sites r)
    (x z:X)(hx:nativeFullH200Mask sites r o x=true)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)(l:Label)(hz:z∈anchors l)
    (hd:dist z x≤(kind l).radius*r-200*r):
    l∈originalFullMandatoryQueries851 sites r kind anchors o:=by
  classical
  have hh:∃s,originalFullSeedOwner851 sites r s=o ∧ ∃y∈sites s,dist x y≤200*r:=by
    simpa [nativeFullH200Mask,ownerH200] using hx
  obtain ⟨s,hs,y,hy,hxy⟩:=hh
  exact (originalFullMandatoryQueryMem851 sites r kind anchors o l).mpr
    ⟨s,hs,z,hz,y,hy,by linarith [dist_triangle z x y]⟩
end
end XuGap.ActualInnerOwnerRefinement851
#print axioms XuGap.ActualInnerOwnerRefinement851.actualOldNativeH200NearSeedInner432
#print axioms XuGap.ActualInnerOwnerRefinement851.actualOldNativeH200NearbyMandatory432
