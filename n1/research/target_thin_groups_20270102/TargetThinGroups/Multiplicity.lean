import TargetThinGroups.Dominance

/-! Write the number of groups as n + 2. This removes a truncated subtraction from every exponent and accounts for the extra factor when there are just two groups. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def screen (c x : ℝ) := Real.exp (-(c * stretch x))

def load (L C c x : ℝ) (n : ℕ) :=
  L ^ (C * ((n : ℝ) + 2)) * Real.exp (-2 * c * (n + 1) * stretch x)

theorem stretch_one (h : 1 ≤ x) : 1 ≤ stretch x :=
  Real.one_le_rpow h (by norm_num)

theorem screen_pos : 0 < screen c x := Real.exp_pos _

theorem screen_le (hc : 0 < c) (h : 1 ≤ x) : screen c x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (zero_le_one.trans (stretch_one h))))

theorem screen_anti (hc : 0 < c) (h : 1 ≤ x) (t : x ≤ y) : screen c y ≤ screen c x := by
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (zero_le_one.trans h) t (by norm_num : (0 : ℝ) ≤ 19/20)) hc.le)

theorem groups (h : 1 ≤ L) (p : 0 ≤ C)
    (e : L ^ (2 * C) ≤ Real.exp (c / 2 * stretch x)) (n : ℕ) :
    L ^ (C * ((n : ℝ) + 2)) ≤ Real.exp (c / 2 * (n + 1) * stretch x) := by
  have t := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans h) _) e (n+1)
  rw [← Real.rpow_mul_natCast (zero_le_one.trans h),← Real.exp_nat_mul,
    Nat.cast_add,Nat.cast_one] at t
  rw [show c / 2 * ((n : ℝ) + 1) * stretch x = (n + 1) * (c / 2 * stretch x) by ring]
  apply le_trans _ t
  apply Real.rpow_le_rpow_of_exponent_le h
  nlinarith [mul_nonneg p (Nat.cast_nonneg (α := ℝ) n)]

end
end TargetThinGroups

#print axioms TargetThinGroups.screen
#print axioms TargetThinGroups.load
#print axioms TargetThinGroups.stretch_one
#print axioms TargetThinGroups.screen_pos
#print axioms TargetThinGroups.screen_le
#print axioms TargetThinGroups.screen_anti
#print axioms TargetThinGroups.groups
