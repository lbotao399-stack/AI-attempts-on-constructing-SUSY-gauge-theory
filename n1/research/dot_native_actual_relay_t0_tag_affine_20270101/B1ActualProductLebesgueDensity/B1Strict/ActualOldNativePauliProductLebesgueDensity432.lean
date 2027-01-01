import ActualOldNativeRelativePauliProductIntegral432
import ActualOldNativeFiniteProductDensity432
/-! Actual finite product positive-hemisphere native Haar in the
literal Pauli coordinates, converted into one true Lebesgue density
for arbitrary fixed replica links. No interacting weight equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open MeasureTheory Set Filter
open scoped BigOperators ENNReal
noncomputable section
theorem actualOldNativePauliDensityNonneg432(v:Fin 3→ℝ):
    0≤actualOldNativePauliDensity432 v:=by unfold actualOldNativePauliDensity432;positivity
theorem actualOldNativePauliDensityMeasurable432:
    Measurable actualOldNativePauliDensity432:=by
  unfold actualOldNativePauliDensity432 actualOldNativePauliRadius432
  fun_prop
theorem actualOldNativePauliDensityIntegrable432:
    Integrable actualOldNativePauliDensity432 (volume.restrict lieOpenBall):=by
  refine ⟨actualOldNativePauliDensityMeasurable432.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall actualOldNativePauliDensityNonneg432)]
  simp_rw [←actualOldNativePauliDensityRebind432]
  have h:((volume.restrict lieOpenBall).withDensity pauliHaarDensity) Set.univ<∞:=by
    rw [←actualOldNativePauliHaarDensityRebind432]
    exact measure_lt_top _ _
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  exact h
variable {I:Type}[Fintype I]
theorem actualOldNativePauliProductLebesgueDensity432:
    Measure.pi (fun _:I=>(volume.restrict lieOpenBall).withDensity pauliHaarDensity)=
      ((volume:Measure (I→Fin 3→ℝ)).restrict (Set.univ.pi (fun _:I=>lieOpenBall))).withDensity
        (fun z=>ENNReal.ofReal (∏i,actualOldNativePauliDensity432 (z i))):=by
  have he:pauliHaarDensity=(fun v=>ENNReal.ofReal (actualOldNativePauliDensity432 v)):=funext actualOldNativePauliDensityRebind432
  rw [he]
  change _ = ((Measure.pi (fun _:I=>(volume:Measure (Fin 3→ℝ)))).restrict
    (Set.univ.pi (fun _:I=>lieOpenBall))).withDensity _
  rw [Measure.restrict_pi_pi]
  exact actualOldNativeFiniteProductDensity432 (fun _:I=>volume.restrict lieOpenBall)
    (fun _=>actualOldNativePauliDensity432) (fun _=>actualOldNativePauliDensityIntegrable432)
    (fun _=>actualOldNativePauliDensityNonneg432)
theorem actualOldNativeRelativeProductLebesgueIntegral432 {E:Type}
    [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
    (q:I→SU2)(F:(I→SU2)→E)(hF:StronglyMeasurable F):
    (∫ U,F U ∂((Measure.pi fun _:I=>XuGap.ActualSU2HaarU01.haar).restrict
      (actualOldNativeRelativeProductHemisphere432 q))) =
    ∫ z in Set.univ.pi (fun _:I=>lieOpenBall),
      (∏i,actualOldNativePauliDensity432 (z i)) • F (actualOldNativeRelativeProductExp432 q z):=by
  have hm:Measurable (fun z:I→Fin 3→ℝ=>ENNReal.ofReal (∏i,actualOldNativePauliDensity432 (z i))):=
    (Finset.measurable_prod _ fun i _=>actualOldNativePauliDensityMeasurable432.comp
      (measurable_pi_apply i)).ennreal_ofReal
  have ht:∀ᵐ z ∂((volume:Measure (I→Fin 3→ℝ)).restrict (Set.univ.pi (fun _:I=>lieOpenBall))),
      ENNReal.ofReal (∏i,actualOldNativePauliDensity432 (z i))<∞:=
    Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  rw [actualOldNativeRelativeProductIntegral432 q F hF,
    actualOldNativePauliProductLebesgueDensity432,
    integral_withDensity_eq_integral_toReal_smul hm ht]
  apply integral_congr_ae
  exact Eventually.of_forall fun z=>by
    dsimp only
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _=>actualOldNativePauliDensityNonneg432 (z i))]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePauliDensityIntegrable432
#print axioms Step17Source.Occupied.Marked.actualOldNativePauliProductLebesgueDensity432

#print axioms Step17Source.Occupied.Marked.actualOldNativeRelativeProductLebesgueIntegral432
