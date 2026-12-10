import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace D06R122MiddleReview
theorem spin_square_sum (a b : ℚ) : (a+b)^2 ≤ 2*(a^2+b^2) := by nlinarith [sq_nonneg (a-b)]

theorem hot_cut (s v cold use : ℚ) (hs : v ≤ s+cold) (hc : cold ≤ use) :
    v-use ≤ s := by linarith

theorem best_four (a b c d : ℚ) : a+b+c+d ≤ 4*max (max a b) (max c d) := by
  have a0 := le_trans (le_max_left a b) (le_max_left (max a b) (max c d))
  have a1 := le_trans (le_max_right a b) (le_max_left (max a b) (max c d))
  have a2 := le_trans (le_max_left c d) (le_max_right (max a b) (max c d))
  have a3 := le_trans (le_max_right c d) (le_max_right (max a b) (max c d))
  linarith

theorem bessel_guard :
    (3:ℚ)/(1-(6/100)^2/12) < 301/100 ∧ (16/100:ℚ)/(301/100)<6/100 := by norm_num

theorem color_gain :
    (99/100:ℚ)*8/4/(301/100)>65/100 := by norm_num

theorem square_pair_guard :
    (8:ℚ)*(1177/50000)*(19902/10000)+(1177/50000)^2/(301/100)<3/8 ∧
    (3/8:ℚ)<8*(1177/50000)*(19901/10000)+2*(1177/50000)^2/(301/100) := by norm_num

#print axioms spin_square_sum
#print axioms hot_cut
#print axioms best_four
#print axioms bessel_guard
#print axioms color_gain
#print axioms square_pair_guard
end D06R122MiddleReview
