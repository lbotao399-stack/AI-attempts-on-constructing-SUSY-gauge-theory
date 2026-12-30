import Mathlib.Analysis.Complex.CauchyIntegral

/-! An absolute angular mean for undivided complex amplitudes. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Metric
open scoped Real
variable {R K : ℝ} {f g : ℂ → ℂ} {w : ℂ}

def angular (R : ℝ) (f : ℂ → ℂ) : ℝ :=
  (∫ θ in (0 : ℝ)..2*π, ‖f (circleMap 0 R θ)‖) / (2*π)

theorem angular_nonneg (R : ℝ) (f : ℂ → ℂ) : 0 ≤ angular R f :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun _ _ => norm_nonneg _))
    Real.two_pi_pos.le

theorem along_circle (hR : 0 ≤ R) (hf : ContinuousOn f (sphere 0 R)) :
    Continuous fun θ => ‖f (circleMap 0 R θ)‖ :=
  (hf.comp_continuous (continuous_circleMap 0 R) (circleMap_mem_sphere 0 hR)).norm

theorem angular_le (hR : 0 ≤ R) (hf : ContinuousOn f (sphere 0 R))
    (hc : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ K) : angular R f ≤ K := by
  apply (div_le_iff₀ Real.two_pi_pos).2
  have h := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    ((along_circle hR hf).intervalIntegrable _ _)
    (intervalIntegrable_const (c := K)) (fun θ _ => hc _ (circleMap_mem_sphere 0 hR θ))
  simpa [mul_comm] using h

theorem angular_integral (hR : 0 ≤ R) (hf : ContinuousOn f (sphere 0 R))
    (hg : CircleIntegrable g 0 R)
    (hb : ∀ z ∈ sphere (0 : ℂ) R, R * ‖g z‖ ≤ K * ‖f z‖) :
    ‖(2 * π * Complex.I : ℂ)⁻¹ • ∮ z in C(0, R), g z‖ ≤ K * angular R f := by
  have hn : ‖(2 * π * Complex.I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by simp [Real.pi_pos.le]
  rw [norm_smul, hn, ← div_eq_inv_mul, angular, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ Real.two_pi_pos.le
  unfold circleIntegral
  refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hg.out.norm
    (((continuous_const (y := K)).mul (along_circle hR hf)).intervalIntegrable _ _) ?_
  intro θ _
  simpa [norm_smul, abs_of_nonneg hR] using hb _ (circleMap_mem_sphere 0 hR θ)

#print axioms OrderedMass.angular
#print axioms OrderedMass.angular_nonneg
#print axioms OrderedMass.along_circle
#print axioms OrderedMass.angular_le
#print axioms OrderedMass.angular_integral

end OrderedMass
end
