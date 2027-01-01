import TargetFree.Reflection
import Paper.Free
import Paper.Symmetry

/-! Use the Euclidean gamma and Majorana matrices of the imported target.
Paper.slash includes the factor I. The common scalar may absorb this convention. -/

namespace TargetFree
open Matrix
noncomputable section
open Paper

theorem slash_unit {x : Axis → ℝ} (hx : x ≠ 0) : IsUnit (slash x) := by
  let s := -(sqr x)
  have hs : s ≠ 0 := neg_ne_zero.mpr (sqr_pos hx).ne'
  apply IsUnit.of_mul_eq_one (s⁻¹ • slash x)
  rw [Matrix.mul_smul,slash_sq]
  change s⁻¹ • s • (1 : Matrix Axis Axis ℂ) = 1
  rw [smul_smul,inv_mul_cancel₀ hs,one_smul]

set_option simprocs false in
theorem charge_right : (-chargeConj) * chargeConj = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [chargeConj, Matrix.mul_apply, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]

def spin (x : Axis → ℝ) (s : ℂ) : Matrix Axis Axis ℂ :=
  s • (slash x * (-chargeConj))

theorem spin_unit {x : Axis → ℝ} {s : ℂ} (hx : x ≠ 0) (hs : s ≠ 0) :
    IsUnit (spin x s) :=
  scale_unit hs ((slash_unit hx).mul (IsUnit.of_mul_eq_one _ charge_right))

end
end TargetFree

#print axioms TargetFree.slash_unit
#print axioms TargetFree.charge_right
#print axioms TargetFree.spin
#print axioms TargetFree.spin_unit
