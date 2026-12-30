import XuGap.WardImbalanceExcess

/-!
# One exponential step pays the second moment with exponential weight
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem cost_twice (x : ℝ) :
    cost (2*x) = cost x * (2+Real.exp x+Real.exp (-x)) := by
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [cost,cost,two_mul,neg_add,Real.exp_add,Real.exp_add]
  linarith only [he]

theorem weighted_cost (x : ℝ) :
    x^2 * Real.exp (|x|/2) ≤ 4 * cost x := by
  have h : Real.exp (|x|/2) ≤ 2+Real.exp (x/2)+Real.exp (-(x/2)) := by
    rcases le_total 0 x with hp|hn
    · rw [abs_of_nonneg hp]
      linarith only [Real.exp_pos (-(x/2))]
    rw [abs_of_nonpos hn,neg_div]
    linarith only [Real.exp_pos (x/2)]
  have hb := mul_le_mul (cost_lower (x/2)) h (Real.exp_pos _).le
    ((sq_nonneg _).trans (cost_lower _))
  rw [← cost_twice,show 2*(x/2) = x by ring] at hb
  linarith only [hb]

#print axioms XuGap.WardImbalance.cost_twice
#print axioms XuGap.WardImbalance.weighted_cost

end XuGap.WardImbalance
