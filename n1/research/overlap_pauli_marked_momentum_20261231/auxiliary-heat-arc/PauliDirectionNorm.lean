import ActualSU2MarkArc

/-! Exact normalization of the owner SU2 subgroup, whose adjoint
angle is -2t in the oriented Pauli basis. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Arc
open Paper Matrix Complex YM.CF
open scoped Matrix.Norms.L2Operator
attribute [local instance] YM.CF.opCStarAlgebra

def directionMatrix : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![0,0,0;0,0,2;0,-2,0],
    !![0,0,-2;0,0,0;2,0,0],
    !![0,2,0;-2,0,0;0,0,0]]

theorem adjointDirection_exact (a:Fin 3) : adjointDirection a=directionMatrix a := by
  ext p q
  fin_cases a <;> fin_cases p <;> fin_cases q <;>
    norm_num [adjointDirection,directionMatrix,Paper.ad,Paper.pauli,Matrix.mul_apply,
      Matrix.trace_fin_two,Fin.sum_univ_two] <;> ring_nf <;> simp

theorem adjointDirection_gram (a:Fin 3) :
    star (adjointDirection a)*adjointDirection a=
      Matrix.diagonal (fun i:Fin 3=> if i=a then (0:ℂ) else 4) := by
  rw [adjointDirection_exact]
  ext p q
  fin_cases a <;> fin_cases p <;> fin_cases q <;>
    norm_num [directionMatrix,Matrix.star_apply,Matrix.mul_apply,Fin.sum_univ_three,
      Matrix.diagonal_apply] <;>
    simp only [show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl,Matrix.cons_val_succ] <;>
    norm_num
  all_goals
    change star (2:ℂ)*2=4
    norm_num [Complex.star_def]

theorem adjointDirection_norm (a:Fin 3) : ‖adjointDirection a‖=2 := by
  let d : Fin 3→ℂ := fun i=>if i=a then 0 else 4
  have hd : ‖d‖=4 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num : 0≤(4:ℝ))).mpr
      intro i
      by_cases h:i=a <;> simp [d,h]
    · let i := a+1
      have hi : i≠a := by
        intro h
        fin_cases a <;> simp [i] at h
      have h := norm_le_pi_norm d i
      simpa [d,hi] using h
  have hr := CStarRing.norm_star_mul_self (x:=adjointDirection a)
  rw [adjointDirection_gram,Matrix.l2_opNorm_diagonal] at hr
  change ‖d‖=‖adjointDirection a‖*‖adjointDirection a‖ at hr
  rw [hd] at hr
  nlinarith [norm_nonneg (adjointDirection a)]

#print axioms adjointDirection_exact
#print axioms adjointDirection_gram
#print axioms adjointDirection_norm
end Step18Aux.LocalHeat.Arc
