import TargetThinGroups.Follower

/-! Both sides of the thin scale use the same displacement and the price of the preceding step. The case of a step through the scale is included. -/

namespace TargetThinGroups
noncomputable section
open Filter Topology
variable {a b c C K L η r x y z : ℝ} {m n s l q : ℕ}
def fall (y t : ℝ) : ℝ :=
  if y ≤ t then (t/y) ^ (-(1:ℝ)/200) else (y/t) ^ (-(1:ℝ)/2)

def rise (x t : ℝ) : ℝ := max 1 ((x/t) ^ ((1:ℝ)/4))

theorem fall_in {t : ℝ} (hy : 0 < y) (ht : 0 < t) : fall y t ∈ Set.Ioc 0 1 := by
  unfold fall
  split
  · rename_i h
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos
      ((one_le_div hy).mpr h) (by norm_num)⟩
  · rename_i h
    exact ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos
      ((one_le_div ht).mpr (le_of_not_ge h)) (by norm_num)⟩

theorem rise_fall {t : ℝ} (hx : 0 < x) (h : x ≤ y) (ht : 0 < t) :
    rise x t * fall y t ≤ 1 := by
  have hy := hx.trans_le h
  have m := fall_in hy ht
  unfold rise
  rw [max_mul_of_nonneg _ _ m.1.le,one_mul]
  apply max_le m.2
  by_cases a : y ≤ t
  · refine (mul_le_of_le_one_left m.1.le ?_).trans m.2
    exact Real.rpow_le_one (by positivity) ((div_le_one ht).mpr (h.trans a)) (by norm_num)
  · apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (div_pos hx ht).le (div_le_div_of_nonneg_right h ht.le) (by norm_num : (0:ℝ) ≤ 1/4))
      m.1.le).trans
    rw [fall, if_neg a, ← Real.rpow_add (div_pos hy ht)]
    exact Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div ht).mpr (le_of_not_ge a))
      (by norm_num)

end
end TargetThinGroups

#print axioms TargetThinGroups.fall
#print axioms TargetThinGroups.rise
#print axioms TargetThinGroups.fall_in
#print axioms TargetThinGroups.rise_fall
