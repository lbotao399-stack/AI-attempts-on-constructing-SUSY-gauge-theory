import ActualOldNativePaperHaarGroupTransportLight432
import ActualOldNativePauliHaarCoordinate432
import ActualPauliHaarDensity
/-! Exact native single-link physical Pauli chart from #2155 original
Paper Haar density, carried by the actual matrix identity measurable
group equivalence. No tree/tag or interacting law transport here. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory Set
open scoped ENNReal B1PaperLite
noncomputable section
def actualOldNativePauliHemisphere432:Set SU2:={u|0<(fundamental u 0 0).re}
def actualOldNativePauliLog432(u:SU2):Fin 3→ℝ:=radialInverse (actualOldNativePauliVector432 u)
theorem actualOldNativePauliHemisphereRebind432:
    actualOldNativePaperMeasEquivLight432 ⁻¹' actualOldNativePauliHemisphere432=positiveHemisphere:=by
  ext u
  rfl
theorem actualOldNativePauliLogRebind432(u:B1PaperLite.SU2):
    actualOldNativePauliLog432 (actualOldNativePaperMeasEquivLight432 u)=physicalPauliLog u:=by
  unfold actualOldNativePauliLog432 physicalPauliLog
  congr 1
theorem actualOldNativePauliHemisphereMeasurable432:MeasurableSet actualOldNativePauliHemisphere432:=by
  have he:actualOldNativePauliHemisphere432=(actualOldNativePaperMeasEquivLight432.symm ⁻¹' positiveHemisphere):=by
    rw [←actualOldNativePauliHemisphereRebind432]
    ext u
    simp
  rw [he]
  exact actualOldNativePaperMeasEquivLight432.symm.measurable positiveHemisphere_measurable
theorem actualOldNativePauliLogMeasurable432:Measurable actualOldNativePauliLog432:=by
  have he:actualOldNativePauliLog432=physicalPauliLog∘actualOldNativePaperMeasEquivLight432.symm:=by
    funext u
    rw [Function.comp_apply,←actualOldNativePauliLogRebind432,MeasurableEquiv.apply_symm_apply]
  rw [he]
  exact physicalPauliLog_measurable.comp actualOldNativePaperMeasEquivLight432.symm.measurable
theorem actualOldNativePauliHaarRestrictedBridge432:
    Measure.map actualOldNativePaperMeasEquivLight432 (B1PaperLite.haar.restrict positiveHemisphere)=
      XuGap.ActualSU2HaarU01.haar.restrict actualOldNativePauliHemisphere432:=by
  ext t ht
  rw [Measure.map_apply actualOldNativePaperMeasEquivLight432.measurable ht,
    Measure.restrict_apply (actualOldNativePaperMeasEquivLight432.measurable ht),
    Measure.restrict_apply ht,←actualOldNativePaperHaarPreservingLight432.map_eq,
    Measure.map_apply actualOldNativePaperMeasEquivLight432.measurable (ht.inter actualOldNativePauliHemisphereMeasurable432)]
  rw [←actualOldNativePauliHemisphereRebind432]
  rfl
theorem actualOldNativePauliHaarDensityRebind432:
    Measure.map actualOldNativePauliLog432
      (XuGap.ActualSU2HaarU01.haar.restrict actualOldNativePauliHemisphere432)=
      (volume.restrict lieOpenBall).withDensity pauliHaarDensity:=by
  rw [←actualOldNativePauliHaarRestrictedBridge432,
    Measure.map_map actualOldNativePauliLogMeasurable432 actualOldNativePaperMeasEquivLight432.measurable]
  have he:actualOldNativePauliLog432∘actualOldNativePaperMeasEquivLight432=physicalPauliLog:=
    funext actualOldNativePauliLogRebind432
  rw [he,actual_SU2_pauli_haar_density]
theorem actualOldNativePauliRadiusRebind432(v:Fin 3→ℝ):
    actualOldNativePauliRadius432 v=pauliRadius v:=by
  simp [actualOldNativePauliRadius432,pauliRadius,bSq,Fin.sum_univ_three]
theorem actualOldNativePauliLogFrame432(v:Fin 3→ℝ)(h:actualOldNativePauliRadius432 v<Real.pi/2):
    actualOldNativePauliLog432 (actualFrameExpGroup v)=v:=by
  rw [actualOldNativePauliRadiusRebind432] at h
  unfold actualOldNativePauliLog432
  rw [actualOldNativeFrameVectorPart432,actualOldNativePauliRadiusRebind432]
  by_cases hz:pauliRadius v=0
  · rw [(pauliRadius_zero_iff v).mp hz]
    funext c
    simp [radialInverse]
  · simp_rw [Real.sinc_of_ne_zero hz]
    exact radialInverse_radialMap v ⟨lt_of_le_of_ne (pauliRadius_nonneg v) (Ne.symm hz),h⟩
theorem actualOldNativePauliDensityRebind432(v:Fin 3→ℝ):
    pauliHaarDensity v=ENNReal.ofReal (actualOldNativePauliDensity432 v):=by
  simp [pauliHaarDensity,actualOldNativePauliDensity432,actualOldNativePauliRadiusRebind432]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePauliHaarDensityRebind432

#print axioms Step17Source.Occupied.Marked.actualOldNativePauliLogFrame432
#print axioms Step17Source.Occupied.Marked.actualOldNativePauliDensityRebind432
