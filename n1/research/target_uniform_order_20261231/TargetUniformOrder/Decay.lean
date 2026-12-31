import TargetUniformOrder.Moment

/-! Pointwise polynomial growth implies a weighted integral bound with fixed exponent. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open FourierTransform
open scoped FourierTransform RealInnerProductSpace NNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem reciprocal_integrable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ q : ℕ, Integrable (fun ξ : E => (weight q ξ)⁻¹) := by
  obtain ⟨q,hq⟩ := Measure.HasTemperateGrowth.exists_integrable (μ := (volume : Measure E))
  refine ⟨q,?_⟩
  exact hq.congr (Eventually.of_forall fun ξ => by
    change (1 + ‖ξ‖) ^ (-(q : ℝ)) = ((1+‖ξ‖)^q)⁻¹
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast])

theorem polynomial_moment {p q : ℕ} {B : ℝ} {L : E → ℂ}
    (hq : Integrable (fun ξ : E => (weight q ξ)⁻¹))
    (hc : Continuous L) (h : ∀ ξ, ‖L ξ‖ ≤ B * weight p ξ) :
    Moment (p+q) L (B * ∫ ξ : E, (weight q ξ)⁻¹) := by
  have hn (ξ : E) : 0 ≤ ‖L ξ‖ / weight (p+q) ξ := by unfold weight;positivity
  have he (ξ : E) : ‖L ξ‖ / weight (p+q) ξ ≤ B * (weight q ξ)⁻¹ := by
    rw [← div_eq_mul_inv,show weight (p+q) ξ = weight p ξ * weight q ξ from pow_add _ _ _]
    have hp : 0 < weight p ξ := by unfold weight;positivity
    have hq' : 0 < weight q ξ := by unfold weight;positivity
    field_simp
    rw [mul_comm (weight p ξ)]
    exact h ξ
  have hi := hq.const_mul B
  constructor
  · refine hi.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun ξ => ?_)
    · exact hc.norm.div (by unfold weight;fun_prop) (fun ξ => by unfold weight;positivity)
    · rw [Real.norm_of_nonneg (hn ξ)]
      exact he ξ
  · rw [← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall hn) hi (Eventually.of_forall he)

end
end TargetReconstruction.UniformOrder
