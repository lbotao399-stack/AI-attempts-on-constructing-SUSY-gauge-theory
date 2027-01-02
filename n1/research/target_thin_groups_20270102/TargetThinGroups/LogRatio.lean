import TargetThinGroups.SmallSlope

/-! For fixed positive running slope K the price satisfies Short (2) at any positive exponent, with no multiplicative loss. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology TargetThinQuotient
variable {x t u δ K C : ℝ} {X M : ℕ → ℝ} {q s : ℕ}
theorem price_bound (hd : 0 < δ) (hK : 0 < K) :
    ∀ᶠ t : ℝ in atTop, ∀ x ≥ t, ∀ y > (0 : ℝ), x - t = K * Real.log y →
      slow 1 x ≤ slow 1 t * y ^ δ := by
  filter_upwards [price_increase (div_pos hd hK)] with t e x ht y hy h
  have v := e x ht
  rw [h,← mul_assoc,div_mul_cancel₀ _ hK.ne'] at v
  unfold slow
  rw [one_mul,one_mul,Real.rpow_def_of_pos hy,← Real.exp_add,Real.exp_le_exp]
  change logPrice x ≤ logPrice t + Real.log y * δ
  linarith

theorem price_before (hx : 0 < x) (hl : 1 ≤ Real.log x) (ht : x ≤ t) :
    slow 1 x ≤ slow 1 t := by
  have u := Real.log_le_log hx ht
  have v := Real.log_le_log (zero_lt_one.trans_le hl) u
  have w := Real.log_nonneg hl
  unfold slow
  rw [one_mul,one_mul,Real.exp_le_exp]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 3

theorem price_across {m r : ℝ} (hx : 0 < x) (hl : 1 ≤ Real.log x)
    (hm : 0 < m) (hr : 0 < r)
    (b : ∀ y ≥ t, ∀ z > (0 : ℝ), y - t = K * Real.log z →
      slow 1 y ≤ slow 1 t * z ^ ((1:ℝ)/4))
    (e : x - t = K * Real.log (m/r)) :
    slow 1 x ≤ slow 1 t * rise m r := by
  have u : 0 ≤ slow 1 t := (Real.exp_pos _).le
  rcases le_total x t with h|h
  · exact (price_before hx hl h).trans
      (le_mul_of_one_le_right u (le_max_left _ _))
  exact (b x h _ (div_pos hm hr) e).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) u)

end
end TargetThinGroups

#print axioms TargetThinGroups.price_bound
#print axioms TargetThinGroups.price_before
#print axioms TargetThinGroups.price_across
