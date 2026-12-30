import XuGap.WardImbalanceExcess

/-!
# Four real evaluations that balance both pure quadratic coefficients
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

def ratio := (1+Real.sqrt 5)/2

def goldStep := Real.log ratio

theorem ratio_large : 1 < ratio := by
  have h := Real.sqrt_nonneg 5
  have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold ratio
  nlinarith

theorem goldStep_pos : 0 < goldStep := Real.log_pos ratio_large

theorem ratio_eq : ratio^2 - ratio = 1 := by
  unfold ratio
  linarith only [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

theorem goldStep_exp : Real.exp goldStep = ratio :=
  Real.exp_log (lt_trans zero_lt_one ratio_large)

theorem goldStep_neg : Real.exp (-goldStep) = ratio-1 := by
  rw [Real.exp_neg,goldStep_exp]
  have hp : 0 < ratio := lt_trans zero_lt_one ratio_large
  apply mul_left_cancel₀ hp.ne'
  rw [mul_inv_cancel₀ hp.ne']
  linarith only [ratio_eq]

def balanced (t : ℝ) := Real.exp t ^ 2 + Real.exp (-t) ^ 2 = 3

theorem balanced_goldStep : balanced goldStep := by
  rw [balanced,goldStep_exp,goldStep_neg]
  linarith only [ratio_eq]

theorem balanced_neg {t : ℝ} (ht : balanced t) : balanced (-t) := by
  rw [balanced,neg_neg,add_comm]
  exact ht

#print axioms XuGap.WardImbalance.ratio
#print axioms XuGap.WardImbalance.goldStep
#print axioms XuGap.WardImbalance.ratio_large
#print axioms XuGap.WardImbalance.goldStep_pos
#print axioms XuGap.WardImbalance.ratio_eq
#print axioms XuGap.WardImbalance.goldStep_exp
#print axioms XuGap.WardImbalance.goldStep_neg
#print axioms XuGap.WardImbalance.balanced
#print axioms XuGap.WardImbalance.balanced_goldStep
#print axioms XuGap.WardImbalance.balanced_neg

end XuGap.WardImbalance
