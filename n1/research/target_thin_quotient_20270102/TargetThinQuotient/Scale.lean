import TargetThinQuotient.Rates

/-! The common logarithmic factor in the thin-window argument. The fourth root allows an arbitrary strictly positive power loss. -/

namespace TargetThinQuotient
noncomputable section
open Filter Topology Real
variable {X M : ℕ → ℝ} {C c η : ℝ}
def slow (C x : ℝ) : ℝ := Real.exp (C * (1 + Real.log (Real.log x)) ^ 3)

theorem slow_one (h : 0 ≤ C) {x : ℝ} (p : 1 ≤ Real.log x) : 1 ≤ slow C x := by
  have a := Real.log_nonneg p
  rw [slow,Real.one_le_exp_iff]
  positivity

theorem slow_bound (a : 0 ≤ C) (b : 0 < c) (d : 0 < η)
    {x t : ℝ} (p : 1 ≤ Real.log x) (hx : 0 < x) (ht : 0 < t)
    (z : c * x ≤ Real.log t) (big : 192 * C / (c * η) ≤ x ^ (1/4 : ℝ)) :
    slow C x ^ 3 ≤ t ^ η := by
  let r := x ^ (1/4 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have e : r ^ 4 = x := by
    unfold r
    rw [←Real.rpow_mul_natCast hx.le]
    norm_num
  have h₁ : 1 + Real.log (Real.log x) ≤ 4 * r := by
    have l := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one p)
    have q := Real.log_le_rpow_div hx.le (show (0 : ℝ) < 1/4 by norm_num)
    unfold r
    linarith
  have h₂ : 0 ≤ 1 + Real.log (Real.log x) := by linarith [Real.log_nonneg p]
  have h₃ : 192 * C ≤ r * (c * η) := (div_le_iff₀ (by positivity)).mp big
  rw [slow,←Real.exp_nat_mul,Real.rpow_def_of_pos ht,Real.exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ 3 * (C * (4 * r) ^ 3) := by gcongr
    _ = 192 * C * r^3 := by ring
    _ ≤ r * (c * η) * r^3 := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = c * x * η := by rw [←e];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right z d.le

end
end TargetThinQuotient

#print axioms TargetThinQuotient.slow
#print axioms TargetThinQuotient.slow_one
#print axioms TargetThinQuotient.slow_bound
