import TargetLocalWard.Eigen
import TargetLocalWard.Axis

/-! The exponential and ordered charts agree on every Pauli axis, for large angles as well as small ones. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}
theorem exp_arc (a : Fin 3) (t : ℝ) :
    NormedSpace.exp ((Complex.I * (t:ℂ)) • pauli a) = (arc a t).val := by
  have hp : Complex.exp (Complex.I * (t:ℂ)) =
      (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  have hm : Complex.exp (-(Complex.I * (t:ℂ))) =
      (Real.cos t : ℂ) - (Real.sin t : ℂ) * Complex.I := by
    rw [mul_comm,← neg_mul,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,
      Complex.ofReal_cos,Complex.ofReal_sin,neg_mul,sub_eq_add_neg]
  apply smul_right_injective (Two) (show (2 : ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [paired,hp,hm]
  ext i j
  simp only [arc, Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  ring

theorem exp_axis (a : Fin 3) (u : Line N) (e : Edge N) :
    exponentiate (axis a u) e = arc a (u e) := by
  apply Subtype.ext
  change NormedSpace.exp (lie (fun b => axis a u b e)) = _
  rw [← exp_arc]
  congr 1
  unfold lie
  rw [Finset.sum_eq_single a]
  · simp [axis_apply]
  · intro b _ h
    simp [axis_apply,Ne.symm h]
  · simp

end
end TargetLocalWard

#print axioms TargetLocalWard.exp_arc
#print axioms TargetLocalWard.exp_axis
