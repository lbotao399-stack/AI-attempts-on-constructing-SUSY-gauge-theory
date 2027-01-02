import TargetThinGroups.Estimate

/-! The logarithm of the scale price in Short (1) has uniformly small slope on a half-line. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
def logPrice (x : ℝ) := (1 + Real.log (Real.log x)) ^ 3
def slope (x : ℝ) := 3 * (1 + Real.log (Real.log x)) ^ 2 * (x⁻¹ / Real.log x)

theorem price_derivative (hx : 0 < x) (hl : 1 ≤ Real.log x) :
    HasDerivAt logPrice (slope x) x := by
  have t := zero_lt_one.trans_le hl
  simpa only [logPrice, slope, Nat.cast_ofNat, Nat.reduceSub, Pi.pow_def] using!
    ((((Real.hasDerivAt_log hx.ne').log t.ne').const_add (1:ℝ)).pow 3)

theorem slope_le (hx : 0 < x) (hl : 1 ≤ Real.log x) :
    ‖slope x‖ ≤ 3 * Real.log x / x := by
  have t := zero_lt_one.trans_le hl
  have a := Real.log_nonneg hl
  have b : 1 + Real.log (Real.log x) ≤ Real.log x := by
    linarith [Real.log_le_sub_one_of_pos t]
  unfold slope
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 2)
    (show (0:ℝ) ≤ 3 by norm_num)) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

end
end TargetThinGroups

#print axioms TargetThinGroups.logPrice
#print axioms TargetThinGroups.slope
#print axioms TargetThinGroups.price_derivative
#print axioms TargetThinGroups.slope_le
