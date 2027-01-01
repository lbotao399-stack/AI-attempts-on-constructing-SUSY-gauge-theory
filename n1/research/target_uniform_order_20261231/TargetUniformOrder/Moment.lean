import TargetUniformOrder.Pullback

/-! A single weighted integral of the frequency response controls every test. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open FourierTransform
open scoped FourierTransform RealInnerProductSpace NNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def weight (p : ℕ) (ξ : E) : ℝ := (1 + ‖ξ‖)^p

def Moment (p : ℕ) (L : E → ℂ) (B : ℝ) : Prop :=
  Integrable (fun ξ => ‖L ξ‖ / weight p ξ) ∧ (∫ ξ, ‖L ξ‖ / weight p ξ) ≤ B

theorem moment_bound {p : ℕ} {L : E → ℂ} {B D : ℝ} (h : Moment p L B) (hD : 0 ≤ D)
    {g : E → ℂ} (hg : ∀ ξ, weight p ξ * ‖g ξ‖ ≤ D) :
    ‖∫ ξ, L ξ * g ξ‖ ≤ B * D := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (h.1.mul_const D) ?_).trans ?_
  · filter_upwards with ξ
    rw [norm_mul,div_mul_eq_mul_div,le_div_iff₀ (by unfold weight;positivity)]
    rw [mul_assoc,mul_comm ‖g ξ‖]
    exact mul_le_mul_of_nonneg_left (hg ξ) (norm_nonneg _)
  · rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right h.2 hD

end
end TargetReconstruction.UniformOrder
