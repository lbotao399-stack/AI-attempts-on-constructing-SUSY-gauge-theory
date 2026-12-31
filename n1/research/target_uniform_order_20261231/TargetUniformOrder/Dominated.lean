import TargetUniformOrder.Decay

/-! Almost-everywhere convergence of polynomially bounded responses against a Schwartz transform. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open FourierTransform
open scoped FourierTransform RealInnerProductSpace NNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem integrable_majorant (g : TestSpace E) (p : ℕ) :
    Integrable (fun ξ : E => weight p ξ * ‖g ξ‖) := by
  simp only [weight,add_pow,one_pow,one_mul,Finset.sum_mul,mul_assoc]
  refine integrable_finsetSum _ (fun i _ => ?_)
  have h := (g.integrable_pow_mul volume (p-i)).const_mul ((p.choose i : ℕ) : ℝ)
  simpa only [mul_left_comm,mul_comm,mul_assoc] using h

theorem response_limit {L : ℕ → E → ℂ} {T : E → ℂ}
    (hl : ∀ᵐ ξ, Tendsto (fun n => L n ξ) atTop (𝓝 (T ξ)))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (L n))
    {B : ℝ} {p : ℕ} (hp : ∀ᶠ n in atTop, ∀ᵐ ξ, ‖L n ξ‖ ≤ B * weight p ξ)
    (g : TestSpace E) :
    Tendsto (fun n => ∫ ξ, L n ξ * g ξ) atTop (𝓝 (∫ ξ, T ξ * g ξ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun ξ => B * (weight p ξ * ‖g ξ‖))
    (hm.mono fun n hn => hn.mul g.continuous.aestronglyMeasurable) ?_
    ((integrable_majorant g p).const_mul B) ?_
  · filter_upwards [hp] with n hn
    filter_upwards [hn] with ξ hξ
    rw [norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
  · filter_upwards [hl] with ξ hξ
    exact hξ.mul_const _

end
end TargetReconstruction.UniformOrder
