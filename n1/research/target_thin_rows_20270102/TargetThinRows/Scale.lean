import TargetThinRows.Joint

/-! A scale calculation independent of the number and positions of the plateaus. Only the exponent 30 of the original choice is used. -/

namespace TargetThinRows
noncomputable section
open Filter Topology

theorem spare {C L : ℝ} (c : 1 ≤ C) (h : (4*C)^30 ≤ L) :
    2 * C^3 ≤ L^((1:ℝ)/10) := by
  have p : 0 ≤ C := by linarith
  have k : ((30:ℕ):ℝ) * (1/10) = 3 := by norm_num
  have e : ((4*C)^30)^((1:ℝ)/10) = (4*C)^3 := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 4*C), k]
    norm_num
  refine le_trans ?_ (le_trans (le_of_eq e.symm) (Real.rpow_le_rpow (by positivity) h (by norm_num)))
  nlinarith only [show 0 ≤ C^3 by positivity]

theorem scale_gap {C L y : ℝ} (c : 1 ≤ C) (l : 1 ≤ L) (h : (4*C)^30 ≤ L)
    (hy : y ≤ C^2 / L) : 2*y*C ≤ L^(-(9:ℝ)/10) := by
  have cp : 0 < C := by linarith
  have lp : 0 < L := by linarith
  calc
    2*y*C ≤ 2*(C^2/L)*C :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by norm_num)) cp.le
    _ = (2*C^3) / L := by ring
    _ ≤ L^((1:ℝ)/10) / L := div_le_div_of_nonneg_right (spare c h) lp.le
    _ = _ := by
      rw [← Real.rpow_sub_one lp.ne']
      norm_num

theorem scale_absorb {C L y : ℝ} (c : 1 ≤ C) (l : 1 ≤ L) (h : (4*C)^30 ≤ L)
    (hy : y ≤ C^2 / L) : L^((1:ℝ)/20) * y * C ≤ 1/2 := by
  have lp : 0 < L := by linarith
  have u := mul_le_mul_of_nonneg_left (scale_gap c l h hy)
    (by positivity : 0 ≤ L^((1:ℝ)/20))
  rw [← Real.rpow_add lp] at u
  have d := Real.rpow_le_one_of_one_le_of_nonpos l
    (show (1:ℝ)/20 + -9/10 ≤ 0 by norm_num)
  linarith only [u,d]

end
end TargetThinRows

#print axioms TargetThinRows.spare
#print axioms TargetThinRows.scale_gap
#print axioms TargetThinRows.scale_absorb
