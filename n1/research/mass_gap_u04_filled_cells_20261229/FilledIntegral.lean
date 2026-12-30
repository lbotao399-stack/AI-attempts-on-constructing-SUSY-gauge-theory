import XuGap.FilledReading
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integration against the reference probabilities

The reference majorant is allowed to carry the product of the
absolute operator norms of cell observations. There is no
independence hypothesis on the physical measure.
-/

noncomputable section
open MeasureTheory
namespace XuGap.Filled

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S : Scale} {B : Data}
    {P : Plan S B} {k cells N : ℕ} {Y : Ω → ℝ} {f : Ω → ℂ}

theorem integrate (ht : B.t ≤ N) (hk : k ≤ B.k * cells)
    (hy : Integrable Y μ) (hn : ∀ᵐ w ∂μ, 0 ≤ Y w)
    (hf : ∀ᵐ w ∂μ, Reading P k cells N (Y w) (f w)) :
    ‖∫ w, f w ∂μ‖ ≤ (∫ w, Y w ∂μ) * P.base ^ cells := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hy.mul_const _) ?_
  filter_upwards [hn,hf] with w hw h
  exact h.norm_le ht hk hw

theorem integrate_one [IsProbabilityMeasure μ] (ht : B.t ≤ N) (hk : k ≤ B.k * cells)
    (hf : ∀ᵐ w ∂μ, Reading P k cells N 1 (f w)) :
    ‖∫ w, f w ∂μ‖ ≤ P.base ^ cells := by
  have h := integrate ht hk (integrable_const (μ := μ) (1:ℝ))
    (Filter.Eventually.of_forall fun _ => zero_le_one) hf
  simpa using h

#print axioms XuGap.Filled.integrate
#print axioms XuGap.Filled.integrate_one

end XuGap.Filled
