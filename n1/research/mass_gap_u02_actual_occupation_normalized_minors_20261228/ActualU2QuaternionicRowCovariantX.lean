import XuGap.ActualU2ReferenceCovariance
import XuGap.ActualU2QuaternionicUnitaryDet
namespace XuGap.ActualU2QuaternionicRowCovariantX
noncomputable section
open scoped Matrix BigOperators
open ActualU2PairPfStandard ActualU2QuaternionicMatrixAlgebra ActualU2QuaternionicUnitaryDet
open ActualU2PairParticleHole ActualU2PhysicalTopFunctional ActualU2OccupiedWardOperators
open ActualU2ReferenceCovariance ActualU2LinearParticleHole ActualU2ExteriorCAR ActualU2FieldExteriorRepresentation
variable {p:ℕ}
def plusMatrix (plus:Fin p→Bool):QMat p:=Matrix.diagonal fun i=>if plus i.1 then 1 else 0
theorem plusMatrix_action (plus:Fin p→Bool) (v:PVec p):plusMatrix plus *ᵥ v=plusProjection plus v := by
  funext i
  rw [plusMatrix,Matrix.mulVec_diagonal]
  change (if plus i.1 then (1:ℂ) else 0)*v i=if plus i.1 then v i else 0
  split_ifs <;> simp
theorem Jstd_action (v:PVec p):Jstd p*ᵥ v=pairJ v := by
  funext i
  rcases i with ⟨a,b⟩
  fin_cases b <;> simp [Jstd,pairMatrix,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,pairJ,partner,pairSign]
theorem plusMatrix_transpose (plus:Fin p→Bool):(plusMatrix plus)ᵀ=plusMatrix plus := by
  ext i j
  by_cases h:i=j
  · subst j; rfl
  · simp [plusMatrix,Matrix.diagonal_apply,h,Ne.symm h]
theorem plusMatrix_commute_transpose (plus:Fin p→Bool) (T:QMat p) (h:T*plusMatrix plus=plusMatrix plus*T):
    Tᵀ*plusMatrix plus=plusMatrix plus*Tᵀ := by
  have hh:=congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_mul,plusMatrix_transpose] at hh
  exact hh.symm
theorem row_symplectic (T:QMat p) (h:qTransform T=T) (hu:T*Tᴴ=1):T*Jstd p*Tᵀ=Jstd p := by
  have ht: Tᵀ*(T.map star)=1 := by
    have hh:=congrArg Matrix.transpose hu
    rw [Matrix.transpose_mul,Matrix.transpose_one] at hh
    have he:(Tᴴ)ᵀ=T.map star:=rfl
    rw [he] at hh
    -- hh is barT*T^T=1; needed same product to apply relation
    exact Matrix.mul_eq_one_comm.mp hh
  have he:(T.map star)*Tᵀ=1:=Matrix.mul_eq_one_comm.mp ht
  rw [quaternion_relation T h,mul_assoc,he,mul_one]
theorem transpose_minus_action (plus:Fin p→Bool) (T:QMat p) (h:T*plusMatrix plus=plusMatrix plus*T) (v:PVec p):
    Tᵀ *ᵥ (minusProjection plus v)=minusProjection plus (Tᵀ *ᵥ v) := by
  unfold minusProjection
  simp only [LinearMap.sub_apply,LinearMap.id_apply,Matrix.mulVec_sub]
  rw [←plusMatrix_action,←plusMatrix_action,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,plusMatrix_commute_transpose plus T h]
theorem dual_transpose_map (T:QMat p) (v:PVec p):(dualOf v).comp T.mulVecLin=dualOf (Tᵀ *ᵥ v) := by
  apply LinearMap.ext
  intro x
  simp only [dualOf,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply]
  change (∑ i,v i*(T *ᵥ x) i)=∑ i,(Tᵀ*ᵥ v) i*x i
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,Matrix.transpose_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring
theorem actual_X_chiral_quaternionic_covariance (plus:Fin p→Bool) (T:QMat p)
    (hq:qTransform T=T) (hu:T*Tᴴ=1) (hp:T*plusMatrix plus=plusMatrix plus*T)
    (v:PVec p) (x:PFock p):
    xLinear plus v (ExteriorAlgebra.map T.mulVecLin x)=ExteriorAlgebra.map T.mulVecLin (xLinear plus (Tᵀ*ᵥ v) x) := by
  apply centered_X_covariant plus plus T.mulVecLin Tᵀ.mulVecLin
  · intro w
    change T *ᵥ (-(pairJ (plusProjection plus (Tᵀ*ᵥ w))))= -(pairJ (plusProjection plus w))
    rw [Matrix.mulVec_neg,←Jstd_action,←Jstd_action,←plusMatrix_action,←plusMatrix_action,
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
    have he:T*(Jstd p*plusMatrix plus)*Tᵀ=Jstd p*plusMatrix plus := by
      calc
        _ = T*Jstd p*(plusMatrix plus*Tᵀ) := by noncomm_ring
        _ = T*Jstd p*(Tᵀ*plusMatrix plus) := by rw [plusMatrix_commute_transpose plus T hp]
        _ = (T*Jstd p*Tᵀ)*plusMatrix plus := by noncomm_ring
        _ = _ := by rw [row_symplectic T hq hu]
    simp only [←Matrix.mul_assoc] at he
    rw [he,Matrix.mulVec_mulVec]
  · intro w
    rw [dual_transpose_map,transpose_minus_action plus T hp]
    rfl
#print axioms plusMatrix_action
#print axioms Jstd_action
#print axioms plusMatrix_transpose
#print axioms plusMatrix_commute_transpose
#print axioms row_symplectic
#print axioms transpose_minus_action
#print axioms dual_transpose_map
#print axioms actual_X_chiral_quaternionic_covariance
end
end XuGap.ActualU2QuaternionicRowCovariantX
