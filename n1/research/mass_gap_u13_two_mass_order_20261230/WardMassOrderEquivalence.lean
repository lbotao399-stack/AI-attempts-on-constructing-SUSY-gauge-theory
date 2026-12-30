import XuGap.WardMassOrderUpper

/-!
# Converses on the fully normalized microscopic space
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

theorem ratio_power (hs : small v h) :
    ratio r v h ^ 8 ≤ curvature r v h ^ 7 * affinity r v h ^ 2 := by
  have hp := pair_pos r hs
  rw [ratio,curvature,affinity,div_pow,div_pow,div_pow,Real.sq_sqrt hp.le,
    div_mul_div_comm, ← pow_succ, ← pow_mul]
  exact div_le_div_of_nonneg_right (two_interpolated r hs) (by positivity)

theorem reversal_power (hs : small v h) (c : ℝ) :
    reversal r v h c ^ 8 ≤
      Real.exp (8*c) * (curvature r v h ^ 7 * affinity r v h ^ 2) := by
  have hr := pow_le_pow_left₀ (reversal_nn r hs c) (reversal_le r hs c) 8
  rw [mul_pow,← Real.exp_nat_mul] at hr
  norm_num at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (ratio_power r hs) (Real.exp_pos _).le)

theorem zero_slack (hs : small v h) (c : ℝ) :
    reversal r v h c ^ 16 ≤
      Real.exp (16*c) * curvature r v h ^ 14 * (4 * reversal r v h 0) := by
  have ha : affinity r v h ^ 4 ≤ 4 * reversal r v h 0 := by
    linarith only [affinity_lower r hs (le_refl 0)]
  have hu := pow_le_pow_left₀ (by positivity) (reversal_power r hs c) 2
  rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    ← Real.exp_nat_mul] at hu
  norm_num at hu
  rw [show 2*(8*c) = 16*c by ring] at hu
  rw [mul_assoc]
  refine hu.trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity))
    (Real.exp_pos _).le

#print axioms XuGap.WardMassOrder.ratio_power
#print axioms XuGap.WardMassOrder.reversal_power
#print axioms XuGap.WardMassOrder.zero_slack

end XuGap.WardMassOrder
