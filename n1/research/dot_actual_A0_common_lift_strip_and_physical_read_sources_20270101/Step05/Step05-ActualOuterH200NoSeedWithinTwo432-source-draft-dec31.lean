import OriginalActualSelectedEnergyRoster851
import OriginalActualCompulsoryOwnerFinal851

/-! Actual original H200 owner annulus excludes every global chosen
typed seed incident site within 2r of the row, including seeds
belonging to another named full owner. It would join that owner by the
literal H500 overlap and then violate the actual H2 union mask. -/
namespace XuGap.ActualSelectedEnergyRoster851
open NativeSchwartz ActualInnerUnionReserve851 ActualInnerOwnerRefinement851
  ActualSeedOwnerCardinality851 ActualCompulsoryOwnerFinal851
open XuGap.MagneticGrid
noncomputable section
variable {Y Seed:Type}[PseudoMetricSpace Y][Fintype Y][Fintype Seed]

theorem actualOuterH200NoSeedWithinTwo432
    (sites:Seed→Finset Y)(r:ℝ)(hr:0≤r)
    (o:originalFullSeedComponent851 sites r)(x:Y)
    (hx:outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) x=true)
    (s:Seed)(y:Y)(hy:y∈sites s):2*r<dist x y:=by
  classical
  have hx' : nativeFullH200Mask sites r o x=true ∧ actualInnerUnionMask sites r o x=false:=by
    simpa [outerOwner] using hx
  have hH:=hx'.1
  simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq] at hH
  obtain ⟨t,ht,z,hz,hxz⟩:=hH
  by_contra! hxy
  have hso:originalFullSeedOwner851 sites r s=o:=by
    by_cases hst:s=t
    · simpa [hst] using ht
    · have h1:y∈originalFullSeedHalo851 sites r s:=by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,y,hy,by rw [dist_self]; positivity⟩
      have h2:y∈originalFullSeedHalo851 sites r t:=by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,z,hz,by linarith [dist_triangle y x z,dist_comm y x]⟩
      have hconn:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=by
        apply SimpleGraph.ConnectedComponent.eq.mpr
        apply SimpleGraph.Adj.reachable
        exact ⟨hst,fun hd=>(Finset.disjoint_left.mp hd) h1 h2⟩
      exact hconn.trans ht
  have hA:actualInnerOwner sites r s∈actualInnerOwnersOfFull sites r o:=by
    apply Finset.mem_image.mpr
    exact ⟨s,(nativeOwnerMembership sites r o s).mpr hso,rfl⟩
  have hI:actualInnerMask sites r (actualInnerOwner sites r s) x=true:=
    (actualInnerMaskMem sites r _ _).mpr ⟨s,rfl,y,hy,hxy⟩
  have hU:actualInnerUnionMask sites r o x=true:=
    (actualInnerUnionMem sites r o x).mpr ⟨_,hA,hI⟩
  rw [hx'.2] at hU
  contradiction

theorem actualOuterH200NearbyMandatory432
    {Label:Type}[Fintype Label](sites:Seed→Finset Y)(r:ℝ)
    (o:originalFullSeedComponent851 sites r)(x z:Y)
    (hx:outerOwner (actualInnerUnionMask sites r o) (nativeFullH200Mask sites r o) x=true)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset Y)(l:Label)
    (hz:z∈anchors l)(hclose:dist z x≤(kind l).radius*r-200*r):
    l∈originalFullMandatoryQueries851 sites r kind anchors o:=by
  classical
  have hx' : nativeFullH200Mask sites r o x=true ∧ actualInnerUnionMask sites r o x=false:=by
    simpa [outerOwner] using hx
  have hH:=hx'.1
  simp only [nativeFullH200Mask,ownerH200,decide_eq_true_eq] at hH
  obtain ⟨t,ht,y,hy,hxy⟩:=hH
  apply (originalFullMandatoryQueryMem851 sites r kind anchors o l).mpr
  exact ⟨t,ht,z,hz,y,hy,by linarith [dist_triangle z x y]⟩

end
end XuGap.ActualSelectedEnergyRoster851
#print axioms XuGap.ActualSelectedEnergyRoster851.actualOuterH200NoSeedWithinTwo432
