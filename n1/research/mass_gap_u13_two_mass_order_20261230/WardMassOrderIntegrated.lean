import XuGap.WardMassOrderApproximate
import XuGap.WardMassOrderCriterion
import XuGap.WardMassOrderDiagonal

/-!
# From noisy observations and three absolute diagonal prices to the probe window
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
open XuGap.WardImbalance
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem measured_window (hs : small v h) (L : ℕ)
    {a b D : ℝ} (hc : fit r a b D v)
    (hl : fit r a b D (step v (-h))) (hu : fit r a b D (step v h))
    {f g w : r.gaugeConfig × r.gaugeConfig → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hi : Integrable w (joint r v h)) (hw : ∀ x, 0 ≤ w x)
    {e d c p : ℝ} (hm : ∀ x, w x < 1 → f x ≤ score v h x.1 + e)
    (hn : ∀ x, w x < 1 → score v h x.2 ≤ g x + d)
    (hr : Real.exp (c+e+d) * (Real.exp (4*D) * (p + attenuation h L)^2) +
      (∫ z, w z ∂joint r v h) < compareAt (joint r v h) f g c) :
    p < window r (Real.sqrt v) (central L) := by
  apply reversed_window r hs L (c := c+e+d)
  have ha := observed r hs hf hg hi hw hm hn c
  have hb := (centered_fit r hs hc hl hu).2
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (sq_nonneg (p + attenuation h L))) (Real.exp_pos (c+e+d)).le
  linarith only [he,hr,ha]

#print axioms XuGap.WardMassOrder.measured_window

end XuGap.WardMassOrder
