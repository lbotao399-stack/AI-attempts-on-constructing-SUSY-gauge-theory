import TargetLabelMotion.Action

/-! Two explicit right angles for the quaternion of the target. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

def diagonal : SL2 := ⟨!![I,0;0,-I], by simp [det_fin_two]⟩

def weyl : SL2 := ⟨!![0,1;-1,0], by simp [det_fin_two]⟩

theorem unitary_weyl : weyl.val ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weyl, Matrix.mul_apply, Fin.sum_univ_two]

set_option maxHeartbeats 900000 in
theorem angle_diagonal : RightAngle diagonal 1 := by
  refine ⟨?_, by simp,
    !![0,1,0,0; -1,0,0,0; 0,0,0,-1; 0,0,1,0], ?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · intro x
    ext i j
    simp only [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [quaternion,pauli,diagonal,Matrix.mulVec,dotProduct,
        Fin.sum_univ_four,Fin.sum_univ_three,Fin.sum_univ_two] <;> ring_nf <;> simp
    ring
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp

set_option maxHeartbeats 900000 in
theorem angle_weyl : RightAngle weyl weyl := by
  refine ⟨unitary_weyl,unitary_weyl,
    !![-1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,1], ?_, ?_⟩
  · intro x
    ext i j
    simp only [Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [quaternion,pauli,weyl,Matrix.mulVec,dotProduct,
        Fin.sum_univ_four,Fin.sum_univ_three,Fin.sum_univ_two] <;> ring
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp

end
end TargetLabelMotion

#print axioms TargetLabelMotion.unitary_weyl
#print axioms TargetLabelMotion.angle_diagonal
#print axioms TargetLabelMotion.angle_weyl
