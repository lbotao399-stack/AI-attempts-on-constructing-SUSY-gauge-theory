import TargetMagneticSupport.Quaternion

/-! Each adjoint colour has at least one minus sign on the two cycles. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open Complex

def flips (i : Fin 4) (a : Fin 3) : Prop := i = 0 ∧ a ≠ 2 ∨ i = 1 ∧ a ≠ 1

def coeff (i : Fin 4) (a : Fin 3) : ℂ := by
  classical
  exact if flips i a then -1 else 1

theorem adj_g (a b : Fin 3) : adjoint g a b = coeff 0 a * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [adjoint,g,Matrix.of_apply,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
      Matrix.mul_apply,Matrix.star_apply] <;>
    norm_num (config := {decide := true}) [pauli,coeff,flips,Matrix.one_apply]

theorem adj_h (a b : Fin 3) : adjoint h a b = coeff 1 a * (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [adjoint,h,Matrix.of_apply,Matrix.trace,Matrix.diag_apply,Fin.sum_univ_two,
      Matrix.mul_apply,Matrix.star_apply] <;>
    norm_num (config := {decide := true}) [pauli,coeff,flips,Matrix.one_apply]

theorem colour (a : Fin 3) : ∃ i, flips i a := by
  by_cases h : a = 2
  · exact ⟨1, Or.inr ⟨rfl,by rw [h]; decide⟩⟩
  · exact ⟨0, Or.inl ⟨rfl,h⟩⟩

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.flips
#print axioms TargetMagneticSupport.coeff
#print axioms TargetMagneticSupport.adj_g
#print axioms TargetMagneticSupport.adj_h
#print axioms TargetMagneticSupport.colour
