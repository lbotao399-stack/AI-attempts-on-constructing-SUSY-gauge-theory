import XuGap.WardMassOrderClip

/-!
# One bounded score supplies a central index window
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem factor_average (hs : small v h) :
    (∫ U, factor r v h U ∂endpointLaw r v h) =
      compensated r v h / partition r v := by
  rw [endpoint_integral r hs]
  have he : (fun U : r.gaugeConfig => weight r.beta (step v h) U * factor r v h U) =
      (fun U => endpoint r v h / partition r v * adjusted r.beta v h U) := by
    funext U
    rw [factor,adjusted,mul_left_comm]
  rw [he,integral_const_mul,← compensated]
  have ha := end_pos r hs
  have hb := part_pos r hs.1
  field_simp
  ring

theorem cap_le (hs : small v h) :
    capped r v h ≤ compensated r v h / partition r v := by
  rw [← factor_average r hs]
  exact integral_mono (clip_int r hs) (factor_int r hs) (fun _ => min_le_left _ _)

theorem cap_damped (hs : small v h) : capped r v h ≤ damped r v h := by
  refine (cap_le r hs).trans ?_
  rw [div_le_iff₀ (part_pos r hs.1),mul_comm]
  exact comp_damped r hs

theorem damped_unit (hv : 0 < v) (h : ℝ) : damped r v h ≤ 1 := by
  have hm := Real.sqrt_pos.mpr hv
  letI : IsProbabilityMeasure (law r (Real.sqrt v)) := normalized _ _ r.geometry.even hm
  have hw : ∀ x, attenuation h x ≤ 1 := fun x =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have he := integral_mono (integrable_charge r _ hm (attenuation_cont h)) (integrable_const (1:ℝ))
    (fun U => hw (indexValue r U))
  simpa [damped] using he

theorem factor_unit (hs : small v h) :
    (∫ U, factor r v h U ∂endpointLaw r v h) ≤ 1 := by
  rw [factor_average r hs,div_le_iff₀ (part_pos r hs.1),one_mul]
  exact (comp_damped r hs).trans (mul_le_of_le_one_right
    (part_pos r hs.1).le (damped_unit r hs.1 h))

#print axioms XuGap.WardMassOrder.factor_average
#print axioms XuGap.WardMassOrder.cap_le
#print axioms XuGap.WardMassOrder.cap_damped
#print axioms XuGap.WardMassOrder.damped_unit
#print axioms XuGap.WardMassOrder.factor_unit

end XuGap.WardMassOrder
