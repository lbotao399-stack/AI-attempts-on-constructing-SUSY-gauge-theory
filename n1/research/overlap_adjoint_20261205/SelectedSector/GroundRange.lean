import SelectedSector.BandRead
import SelectedSector.Coefficient

/-! The full zero space on a central set is the image of the
restricted L² coefficients. Equality is on the common Hilbert space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
    (C : Common S F Λ) {A : Set Λ} (hA : MeasurableSet A) {d : ℝ}

include hA in
theorem Common.low_projection (he : S.cut d * C.p A = S.cut 0 * C.p A) (x : H) :
    ∃ c : Lp ℂ 2 C.ν, C.rn x =ᵐ[C.ν] c ∧
      S.cut d (C.p A x) = actualRNScalarGroundMap C.p C.P
        (actualRNScalarRestrict C.p C.P c A hA) := by
  obtain ⟨c,hc,hr⟩ := C.rep x
  refine ⟨c,hr,?_⟩
  rw [←ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.mul_apply,←C.local_cut A hA,←hc]
  exact actualRNScalarGround_restrict C.p C.P C.total C.ground C.move C.cyclic c A hA

include hA in
theorem Common.low_range (he : S.cut d * C.p A = S.cut 0 * C.p A) :
    range (fun x => S.cut d (C.p A x)) =
      range (fun c : Lp ℂ 2 C.ν => actualRNScalarGroundMap C.p C.P
        (actualRNScalarRestrict C.p C.P c A hA)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨c,_,hc⟩ := C.low_projection hA he x
    exact ⟨c,hc.symm⟩
  rintro _ ⟨c,rfl⟩
  refine ⟨actualRNScalarGroundMap C.p C.P c,?_⟩
  dsimp only
  rw [←ContinuousLinearMap.mul_apply,he,ContinuousLinearMap.mul_apply,←C.local_cut A hA,
    actualRNScalarGroundMap_fixed C.p C.P C.total C.ground C.move]
  exact actualRNScalarGround_restrict C.p C.P C.total C.ground C.move C.cyclic c A hA

#print axioms XuGap.SelectedSector.Common.low_projection
#print axioms XuGap.SelectedSector.Common.low_range
end XuGap.SelectedSector
