import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Interval
open Complex Metric

namespace XuGap.NativeConnectedGradeCauchy947
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/- The actual labelwise circle bound, in its own complete
coefficient norm. No scalar positivity of the label needed. -/
omit [CompleteSpace E] in
theorem cauchy_norm_le_circle_sup (f : ℂ→E) (R : ℝ) (hR : 0<R)
    (M : ℝ) (hM : ∀z∈sphere (0:ℂ) R,‖f z‖≤M) (k : ℕ) :
    ‖cauchyPowerSeries f 0 R k‖≤M*(R⁻¹)^k := by
  have hi : ‖∫ θ:ℝ in (0)..2*Real.pi,‖f (circleMap 0 R θ)‖‖≤
      M*|2*Real.pi-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ _
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact hM _ (circleMap_mem_sphere _ hR.le _)
  have hi' : (∫ θ:ℝ in (0)..2*Real.pi,‖f (circleMap 0 R θ)‖)≤
      M*(2*Real.pi) := by
    rw [sub_zero,abs_of_pos Real.two_pi_pos] at hi
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hi)
  have hp : (2*Real.pi)⁻¹*(∫ θ:ℝ in (0)..2*Real.pi,‖f (circleMap 0 R θ)‖)≤M := by
    calc
      _≤(2*Real.pi)⁻¹*(M*(2*Real.pi)) :=
        mul_le_mul_of_nonneg_left hi' (inv_nonneg.mpr Real.two_pi_pos.le)
      _=M:=by field_simp [Real.pi_ne_zero]
  refine (norm_cauchyPowerSeries_le f 0 R k).trans ?_
  rw [abs_of_pos hR]
  exact mul_le_mul_of_nonneg_right hp (pow_nonneg (inv_nonneg.mpr hR.le) _)

/-- Genuine Cauchy power series of the actual selected
grade function, assuming the actual needed closed-disc
differentiability. Radius from the original grade budget. -/
theorem actual_grade_cauchy (f : ℂ→E) (R : NNReal) (hR : 0<R)
    (hf : DifferentiableOn ℂ f (closedBall (0:ℂ) R))
    (M : ℝ) (hM : ∀z∈sphere (0:ℂ) R,‖f z‖≤M) :
    HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R ∧
      ∀k,‖cauchyPowerSeries f 0 R k‖≤M*(((R:ℝ)⁻¹)^k) := by
  refine ⟨DifferentiableOn.hasFPowerSeriesOnBall hf hR,?_⟩
  intro k
  exact cauchy_norm_le_circle_sup f (R:ℝ) (by exact_mod_cast hR) M hM k

end
end XuGap.NativeConnectedGradeCauchy947

#print axioms XuGap.NativeConnectedGradeCauchy947.cauchy_norm_le_circle_sup
#print axioms XuGap.NativeConnectedGradeCauchy947.actual_grade_cauchy
