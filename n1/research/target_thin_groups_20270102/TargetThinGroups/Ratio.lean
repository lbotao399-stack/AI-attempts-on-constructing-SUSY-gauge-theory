import TargetThinGroups.Control

/-! Absorb the actual variable scale ratio and the pre-ratio constant from Generation §2. The latter is evaluated at the same level as the ratio. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
variable {L D c J B F P : ℝ} {L₀ J₀ p₀ g₀ h₀ Y : ℕ → ℝ} {l n : ℕ}
theorem ratio_price (h : 1 ≤ u) (e : C ≤ u)
    (p : 0 < L) (b : Real.log L ≤ C * u ^ ((1:ℝ)/10)) :
    L ≤ Real.exp (u ^ 3) := by
  rw [← Real.log_le_log_iff p (Real.exp_pos _),Real.log_exp]
  have s : u ^ ((1:ℝ)/10) ≤ u ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le h (by norm_num)
  exact b.trans ((mul_le_mul e s (Real.rpow_nonneg (by linarith) _)
    (zero_le_one.trans h)).trans (by rw [show u^3 = u * u^2 by ring]))

theorem ratio_order (h : 1 ≤ L) (m : L ≤ x)
    (f : J ≤ L ^ ((1:ℝ)/600) * L) : J ≤ x ^ (2:ℝ) := by
  have d : L ^ ((1:ℝ)/600) ≤ L :=
    (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/600 ≤ 1)).trans_eq
      (Real.rpow_one L)
  apply f.trans
  rw [Real.rpow_two,sq]
  exact mul_le_mul (d.trans m) m (zero_le_one.trans h) (zero_le_one.trans (h.trans m))

end
end TargetThinGroups

#print axioms TargetThinGroups.ratio_price
#print axioms TargetThinGroups.ratio_order
