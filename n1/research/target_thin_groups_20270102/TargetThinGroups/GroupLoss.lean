import TargetThinGroups.Multiplicity

/-! Reserve half of one unit of exponent for the multiplicity and half for all fixed factors in the nonlinear recursion. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
theorem load_pos (h : 1 ≤ L) : 0 < load L C c x n :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le h) _) (Real.exp_pos _)

theorem pay (h : 1 ≤ L) (x₁ : 1 ≤ x) (hc : 0 < c) (p : 0 ≤ C)
    (e : L ^ (2 * C) ≤ Real.exp (c / 2 * stretch x))
    (t : 0 ≤ K) (f : K ≤ Real.exp (c / 2 * stretch x)) (n : ℕ) :
    load L C c x n * K ≤ screen c x := by
  have hx := zero_le_one.trans (stretch_one x₁)
  unfold load screen
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (groups h p e n) (Real.exp_pos _).le)
    f t (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg (mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)) hx]

theorem cross_scale (p : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ x → ∀ n : ℕ,
      y ^ (C * ((n : ℝ) + 2)) ≤ Real.exp (c / 2 * (n + 1) * stretch x) := by
  filter_upwards [dominates (half_pos hc) 1 (2*C)] with x e
  rw [one_mul] at e
  intro y h t n
  exact groups h p ((Real.rpow_le_rpow (zero_le_one.trans h) t
    (mul_nonneg (by norm_num) p)).trans e) n

end
end TargetThinGroups

#print axioms TargetThinGroups.load_pos
#print axioms TargetThinGroups.pay
#print axioms TargetThinGroups.cross_scale
