import TargetLocalWard.Exponential

/-! Pauli half turns on the exponential field implement the same colour signs as on the ordered field. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}
theorem pass_lie (a : Fin 3) (v : Fin 3 → ℝ) :
    (pole a).val * lie v = lie (fun b => reflectAxis a b (v b)) * (pole a).val := by
  rw [pole_val,lie,lie,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a = b
  · subst b
    simp only [reflectAxis,if_true,smul_mul_assoc,mul_smul_comm]
    module
  · simp only [reflectAxis,if_neg h,smul_mul_assoc,mul_smul_comm,cross a b h,
      Complex.ofReal_neg]
    module

theorem pass_exp (a : Fin 3) (v : Fin 3 → ℝ) :
    pole a * rotation v = rotation (fun b => reflectAxis a b (v b)) * pole a := by
  let +nondep : NormedAlgebra ℚ Two := .restrictScalars ℚ ℂ Two
  apply Subtype.ext
  exact (show SemiconjBy _ _ _ from pass_lie a v).exp_right

theorem turn_expo (a : Fin 3) (x : Frame N) :
    gaugeTransform (fun _ => pole a) (exponentiate x) = exponentiate (turn a x) := by
  funext e
  simp only [gaugeTransform,exponentiate,turn_apply,pass_exp,mul_assoc,mul_inv_cancel,mul_one]

end
end TargetLocalWard

#print axioms TargetLocalWard.pass_lie
#print axioms TargetLocalWard.pass_exp
#print axioms TargetLocalWard.turn_expo
