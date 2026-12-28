import XuGap.QuartetBand

/-!
# A finite loss budget independent of the number of links

Bernoulli's inequality removes the volume power when the ball
radius is chosen at the inverse of the number of minus slots times
the reference inverse bound.
-/

noncomputable section
namespace XuGap

structure bandBudget (n : ℕ) (C κ p θ : ℝ) : Prop where
  floor : 0 ≤ p
  window : 0 ≤ κ
  radius : θ < 1
  regular : C*θ < 1
  loss : 2*(windowBound C κ θ)^2 ≤ 1/2
  size : (6*n^4:ℝ) * (C*θ) ≤ 1/2

variable {n : ℕ} {C κ p θ : ℝ}

theorem bandBudget.det_bound (a : bandBudget n C κ p θ) :
    1/2 ≤ (1-C*θ)^(6*n^4) := by
  have he := one_add_mul_le_pow (show -2 ≤ -(C*θ) by linarith only [a.regular]) (6*n^4)
  rw [← sub_eq_add_neg] at he
  push_cast at he
  linarith only [he,a.size]

theorem bandBudget.half (a : bandBudget n C κ p θ) :
    1/2 * p ≤ quartetYield n C κ p θ := by
  have he := mul_le_mul_of_nonneg_right a.det_bound a.floor
  exact he.trans (le_mul_of_one_le_left
    (le_trans (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) a.floor) he)
    (show 1 ≤ 2*(1-2*(windowBound C κ θ)^2) by linarith only [a.loss]))

end XuGap

#print axioms XuGap.bandBudget.det_bound
#print axioms XuGap.bandBudget.half
