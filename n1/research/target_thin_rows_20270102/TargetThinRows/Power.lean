import TargetThinRows.Scale

/-! The mismatch in the two column dimensions is exactly one power of the blocking factor. The remaining gain absorbs all fixed one-step constants. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

theorem cancel_weight {a b C L w : ℝ} (p : 0 ≤ b) (c : 0 ≤ C) (l : 0 < L)
    (h : a ≤ C * L ^ (w-4)) (g : b ≤ C * L ^ (-(w-3))) :
    a*b ≤ C^2 / L := by
  refine (mul_le_mul h g p (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm,← Real.rpow_add l,show w-4 + -(w-3) = -1 by ring,
    Real.rpow_neg_one, pow_two, div_eq_mul_inv]

theorem step_gap {a b C L : ℝ} (p : 0 ≤ a) (p' : 0 ≤ b)
    (c : 1 ≤ C) (l : 1 ≤ L) (h : (4*C)^30 ≤ L)
    (k : a*b ≤ C^2/L) : a*b ≤ 1/2 := by
  have t := Real.one_le_rpow l (by norm_num : 0 ≤ (1:ℝ)/20)
  have z := mul_nonneg p p'
  exact (le_mul_of_one_le_left z t).trans
    ((le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans t) z) c).trans
      (scale_absorb c l h k))

theorem enough {C L : ℝ} {j : ℕ} (c : 1 ≤ C) (hj : 1 ≤ j)
    (h : (4*C)^(1000*j) ≤ L) : (4*C)^30 ≤ L :=
  (pow_le_pow_right₀ (by linarith : 1 ≤ 4*C) (by omega : 30 ≤ 1000*j)).trans h

end
end TargetThinRows

#print axioms TargetThinRows.cancel_weight
#print axioms TargetThinRows.step_gap
#print axioms TargetThinRows.enough
