import XuGap.WardMassOrderClip

/-!
# A bounded score covers the order event up to an integrable multiplier
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem factor_product (hs : small v h) (U V : r.gaugeConfig) (c : ℝ) :
    factor r v (-h) U * (Real.exp c * curvature r v h * factor r v h V) =
      Real.exp (score v h U+c + -score v h V) := by
  have hu := end_pos r hs
  have hd := end_pos r (small_neg hs)
  have hz := part_pos r hs.1
  rw [factor,factor,score_neg,neg_neg,curvature,pairTotal,Real.exp_add,Real.exp_add]
  field_simp
  ring

theorem truncated {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 ≤ a*b) :
    1 ≤ min a 1 * (1+b) := by
  rcases le_total a 1 with hl | hl
  · rw [min_eq_left hl,mul_add,mul_one]
    linarith only [ha,h]
  · rw [min_eq_right hl,one_mul]
    exact le_add_of_nonneg_right hb

theorem cover (hs : small v h) (c : ℝ) (z : r.gaugeConfig × r.gaugeConfig) :
    (event (score v h) c).indicator (fun _ => (1:ℝ)) z ≤
      min (factor r v (-h) z.1) 1 *
        (1 + Real.exp c * curvature r v h * factor r v h z.2) := by
  have ha := (factor_pos r (small_neg hs) z.1).le
  have hb := (mul_pos (mul_pos (Real.exp_pos c) (curve_pos r hs)) (factor_pos r hs z.2)).le
  simp only [Set.indicator,event,Set.mem_setOf_eq]
  split
  · apply truncated ha hb
    rw [factor_product r hs,Real.one_le_exp_iff]
    linarith
  · exact mul_nonneg (le_min ha zero_le_one) (add_nonneg zero_le_one hb)

#print axioms XuGap.WardMassOrder.factor_product
#print axioms XuGap.WardMassOrder.truncated
#print axioms XuGap.WardMassOrder.cover

end XuGap.WardMassOrder
