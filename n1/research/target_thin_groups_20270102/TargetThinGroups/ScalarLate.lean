import TargetThinGroups.ScalarWeight

/-! A single threshold for scalar extraction, uniform even when the cost is summed over all multiplicities rather than bounded by a supremum. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
variable {J D B t P ρ p g h v : ℝ}
variable {X p₀ g₀ h₀ : ℕ → ℝ}
open Finset
def prepared (L D c J B x : ℝ) : Prop :=
  late L D c J B x ∧
  screen c x ≤ 1/2 ∧ x^4 * screen (c/2) x ≤ x⁻¹ ∧
  L ^ (2*D) ≤ Real.exp (c/2 * stretch x) ∧
  ∀ p, p ≤ B * x ^ ((1:ℝ)/40) → reserve J p ≤ Real.exp (c/2 * stretch x)

theorem eventually_prepared (hl : 1 ≤ L) (hd : 0 ≤ D) (hc : 0 < c)
    (hj : 0 ≤ J) (B : ℝ) : ∀ᶠ x in atTop, prepared L D c J B x := by
  filter_upwards [eventually_late hl hd hc hj B,dominates hc 2 0,
    scalar_decay (half_pos hc),dominates (half_pos hc) (L^(2*D)) 0,
    dominates (half_pos hc) (reserve J B) (1/40)] with x l h r t e
  rw [Real.rpow_zero,mul_one] at h t
  refine ⟨l,?_,r,t,?_⟩
  · rw [screen,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  intro p hp
  apply le_trans _ e
  unfold reserve
  rw [mul_assoc (4 * (1 + J))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith [Real.one_le_rpow l.1 (by norm_num : (0:ℝ) ≤ 1/40)]

end
end TargetThinGroups

#print axioms TargetThinGroups.prepared
#print axioms TargetThinGroups.eventually_prepared
