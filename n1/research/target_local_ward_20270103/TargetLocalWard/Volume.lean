import TargetLocalWard.Arcs

/-! Special unitarity of the true matrix exponential. In dimension two preservation of the alternating form fixes the determinant with its sign. -/

namespace TargetLocalWard
noncomputable section
open Filter Topology Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}
abbrev Two := Matrix (Fin 2) (Fin 2) ℂ

def form : Two := !![0,1;-1,0]

theorem form_det (U : Two) :
    (U * form * Uᵀ) 0 1 = U.det := by
  simp [mul_apply,Fin.sum_univ_two,form,det_fin_two]
  ring

theorem det_unit (A : Two) (h : -A * form = form * Aᵀ) :
    (NormedSpace.exp A).det = 1 := by
  let +nondep : NormedAlgebra ℚ Two := .restrictScalars ℚ ℂ Two
  have sc : SemiconjBy form Aᵀ (-A) := h.symm
  have t : form * NormedSpace.exp (Aᵀ) = NormedSpace.exp (-A) * form := sc.exp_right
  rw [Matrix.exp_transpose] at t
  rw [← form_det, mul_assoc, t, ← mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right,
    add_neg_cancel,NormedSpace.exp_zero,one_mul]
  rfl

theorem traceless_det (A : Two) (h : A.trace = 0) : (NormedSpace.exp A).det = 1 := by
  apply det_unit
  rw [trace_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [form, mul_apply,Fin.sum_univ_two] <;>
    first | linear_combination h | linear_combination -h

end
end TargetLocalWard

#print axioms TargetLocalWard.Two
#print axioms TargetLocalWard.form
#print axioms TargetLocalWard.form_det
#print axioms TargetLocalWard.det_unit
#print axioms TargetLocalWard.traceless_det
