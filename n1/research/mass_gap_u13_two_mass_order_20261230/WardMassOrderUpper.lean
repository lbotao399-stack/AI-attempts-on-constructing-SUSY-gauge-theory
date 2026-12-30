import XuGap.WardMassOrderObservations

/-!
# A trace comparison at any additive slack bounds the damped index
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem adj_neg (U : r.gaugeConfig) (v h : ℝ) :
    adjusted r.beta v (-h) U =
      weight r.beta (step v (-h)) U * Real.exp (score v h U) := by
  rw [adjusted,score_neg,neg_neg]

theorem reversal_le (hs : small v h) (c : ℝ) :
    reversal r v h c ≤ Real.exp c * ratio r v h := by
  letI := links_probability r.geometry.n
  have hi : Integrable (fun U => weight r.beta (step v (-h)) U * Real.exp (score v h U))
      (linkMeasure r.geometry.n) := by
    simp_rw [← adj_neg r]
    exact adj_int r (small_neg hs)
  have h' := cross_le
    (fun U => weight_nn _ U r.geometry.even (step_range (small_neg hs)).1)
    (fun U => weight_nn _ U r.geometry.even (step_range hs).1)
    (score_cont h hs.1 (central_lt hs)).measurable (weight_int r _) (weight_int r _)
    hi (adj_int r hs) c
  simp_rw [← adj_neg r] at h'
  rw [reversal,ratio,← mul_div_assoc]
  exact div_le_div_of_nonneg_right h' (pair_pos r hs).le

theorem ratio_damped (hs : small v h) :
    ratio r v h ≤ curvature r v h * damped r v h ^ 2 := by
  rw [ratio,curvature,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (two_damped r hs) (pair_pos r hs).le

theorem compare_damped (hs : small v h) (c : ℝ) :
    reversal r v h c ≤ Real.exp c * (curvature r v h * damped r v h ^ 2) :=
  (reversal_le r hs c).trans (mul_le_mul_of_nonneg_left
    (ratio_damped r hs) (Real.exp_pos _).le)

#print axioms XuGap.WardMassOrder.adj_neg
#print axioms XuGap.WardMassOrder.reversal_le
#print axioms XuGap.WardMassOrder.ratio_damped
#print axioms XuGap.WardMassOrder.compare_damped

end XuGap.WardMassOrder
