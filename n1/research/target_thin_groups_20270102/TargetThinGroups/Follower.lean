import TargetThinGroups.Start

/-! The exponent on an ordinary group pays the polynomial increase of the price at the preceding step. A multi-group remainder gets the full stretched exponential. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def ordinary (C r x : ℝ) := C * r * x ^ (-(1:ℝ)/20)

theorem ordinary_le (h : 1 ≤ x) (u : 0 ≤ C) (v : 0 ≤ r) :
    ordinary C r x ≤ C*r := by
  have e : x ^ (-(1:ℝ)/20) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num)
  exact mul_le_of_le_one_right (mul_nonneg u v) e

theorem ordinary_pay {B p : ℝ} (hx : 1 ≤ x) (t : x ≤ y)
    (hb : 0 ≤ B) (u : 0 ≤ C) (v : 0 ≤ r)
    (hp : p ≤ B * x ^ ((1:ℝ)/40)) :
    p * ordinary C r y ≤ B * C * r := by
  have hy := hx.trans t
  have n : 0 ≤ y := zero_le_one.trans hy
  unfold ordinary
  calc
    _ ≤ (B * y ^ ((1:ℝ)/40)) * (C * r * y ^ (-(1:ℝ)/20)) :=
      mul_le_mul_of_nonneg_right (hp.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans hx) t (by norm_num)) hb)) (by positivity)
    _ = B*C*r * (y ^ ((1:ℝ)/40) * y ^ (-(1:ℝ)/20)) := by ring
    _ ≤ _ := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hy)]
      exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num))

theorem screen_pay (hc : 0 < c) (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ p : ℝ, p ≤ B * x ^ ((1:ℝ)/40) → ∀ y : ℝ, x ≤ y →
      p * screen c y ≤ 1 := by
  filter_upwards [dominates hc B (1/40),eventually_ge_atTop (1:ℝ)] with x h hx
  intro p hp y t
  unfold screen
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  apply (hp.trans h).trans
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zero_le_one.trans hx) t (by norm_num : (0:ℝ) ≤ 19/20)) hc.le)

end
end TargetThinGroups

#print axioms TargetThinGroups.ordinary
#print axioms TargetThinGroups.ordinary_le
#print axioms TargetThinGroups.ordinary_pay
#print axioms TargetThinGroups.screen_pay
