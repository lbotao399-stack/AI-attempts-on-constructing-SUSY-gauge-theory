import TargetThinGroups.GroupLoss

/-! A single starting scale works simultaneously for every number of groups, every admissible price and the later scalar read. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def reserve (J p : ℝ) := 4 * (1 + J) * (1 + p)

theorem reserve_pos {J p : ℝ} (j : 0 ≤ J) (hp : 0 ≤ p) : 0 < reserve J p := by
  unfold reserve
  positivity

theorem start {B J : ℝ} (h : 1 ≤ L) (hc : 0 < c) (t : 0 ≤ C) (j : 0 ≤ J) :
    ∀ᶠ x : ℝ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ B * x ^ ((1:ℝ)/40) →
      ∀ n : ℕ, load L C c x n * reserve J p ≤ screen c x := by
  filter_upwards [eventually_ge_atTop (1:ℝ), dominates (half_pos hc) (L^(2*C)) 0,
    dominates (half_pos hc) (reserve J B) (1/40)] with x hx a u
  rw [Real.rpow_zero,mul_one] at a
  intro p hp hb n
  apply pay h hx hc t a (reserve_pos j hp).le _ n
  apply le_trans _ u
  unfold reserve
  have w := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/40)
  rw [mul_assoc (4 * (1 + J))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

end
end TargetThinGroups

#print axioms TargetThinGroups.reserve
#print axioms TargetThinGroups.reserve_pos
#print axioms TargetThinGroups.start
