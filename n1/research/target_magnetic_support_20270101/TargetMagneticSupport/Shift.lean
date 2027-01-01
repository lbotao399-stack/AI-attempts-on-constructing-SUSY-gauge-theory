import TargetMagneticSupport.SignedShift

/-! The signed shifts are unitary and commute, independently of the seam location. -/

namespace TargetMagneticSupport
open MeasureTheory Filter Paper TargetReconstruction
open scoped Topology
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+}

variable (b : Lattice N)

theorem unitarity (i : Fin 4) : periodicHopping (seamAt b) i ∈ unitary _ := by
  suffices z : star (periodicHopping (seamAt b) i) * periodicHopping (seamAt b) i = 1 from
    ⟨z,_root_.mul_eq_one_comm.mp z⟩
  apply Matrix.mulVec_injective
  funext v ⟨x,s,a⟩
  rw [← Matrix.mulVec_mulVec,backward,forward,sub_add_cancel,← mul_assoc,square_sign,
    one_mul,Matrix.one_mulVec]

theorem stay (x : Lattice N) {i j : Fin 4} (a : Fin 3) (h : i ≠ j) :
    signAt b (x+unitStep i) j a = signAt b x j a := by
  simp only [signAt,Pi.add_apply,step_other h,add_zero]

theorem commuting (i j : Fin 4) :
    Commute (periodicHopping (seamAt b) i) (periodicHopping (seamAt b) j) := by
  by_cases e : i = j
  · subst j
    exact Commute.refl _
  unfold Commute SemiconjBy
  apply Matrix.mulVec_injective
  funext v ⟨x,s,a⟩
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,forward,forward,forward,forward,
    stay b x a e,stay b x a (Ne.symm e),add_right_comm x (unitStep i),mul_left_comm]

end
end TargetMagneticSupport

#print axioms TargetMagneticSupport.unitarity
#print axioms TargetMagneticSupport.stay
#print axioms TargetMagneticSupport.commuting
