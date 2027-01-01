import TargetReconstruction.Twisted.Nonneg

/-! Two anticommuting lifts in the specified Pauli basis. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
open Complex

def g : SU2 :=
  ⟨!![I,0;0,-I], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]
    · simp [Matrix.det_fin_two]⟩

def h : SU2 :=
  ⟨!![0,1;-1,0], by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.star_apply]
    · simp [Matrix.det_fin_two]⟩

theorem anti : minusOne * (g*h) = h*g := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (g.val * h.val) = h.val * g.val
  rw [neg_mul,one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g,h,Matrix.mul_apply,Fin.sum_univ_two]

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.g
#print axioms TargetMagneticSupport.h
#print axioms TargetMagneticSupport.anti
