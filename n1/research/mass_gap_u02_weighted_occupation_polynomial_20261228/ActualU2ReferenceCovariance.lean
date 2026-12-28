import XuGap.ActualU2NativeCenteredIdentity
import XuGap.ActualU2ExteriorDerivation
namespace XuGap.ActualU2ReferenceCovariance
noncomputable section
open scoped Matrix BigOperators
open CliffordAlgebra ActualU2ExteriorBerezin ActualU2PairParticleHole ActualU2LinearParticleHole
open ActualU2PhysicalTopFunctional ActualU2ReferenceBra ActualU2ExteriorCAR ActualU2OccupiedWardOperators
open ActualU2ExteriorGaussianExpansion ActualU2FieldColumn ActualU2PairWardTransfer
variable {N p q:ℕ}
theorem berezin_map_det (T:Matrix (Fin N) (Fin N) ℂ):
    (berezin N).comp (ExteriorAlgebra.map T.mulVecLin).toLinearMap=T.det • berezin N := by
  apply ExteriorAlgebra.lhom_ext
  intro d
  apply AlternatingMap.ext
  intro f
  simp only [LinearMap.compAlternatingMap_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,LinearMap.smul_apply]
  rw [ExteriorAlgebra.map_apply_ιMulti]
  by_cases hd:d=N
  · subst d
    rw [berezin_top,berezin_top]
    let F:Matrix (Fin N) (Fin N) ℂ:=f
    have hh:(fun j=>T.mulVecLin (f j))=F*Tᵀ := by
      ext i j
      simp [F,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.mul_apply,mul_comm]
    change Matrix.det (T.mulVecLin ∘ f)=T.det * F.det
    rw [show T.mulVecLin ∘ f=F*Tᵀ from hh,Matrix.det_mul,Matrix.det_transpose,mul_comm]
  · rw [berezin_other_degree N d hd,berezin_other_degree N d hd,smul_zero]
theorem referenceBra_covariant {V:Type*} [AddCommGroup V] [Module ℂ V]
    (P:V→ₗ[ℂ](Fin N→ℂ)) (L:V→ₗ[ℂ]V) (T:Matrix (Fin N) (Fin N) ℂ)
    (h:P.comp L=T.mulVecLin.comp P) (hd:T.det=1) (x:ExteriorAlgebra ℂ V):
    referenceBra N P (ExteriorAlgebra.map L x)=referenceBra N P x := by
  unfold referenceBra
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
  have h1:=congrArg (fun F=>F x) (ExteriorAlgebra.map_comp_map L P)
  have h2:=congrArg (fun F=>F x) (ExteriorAlgebra.map_comp_map P T.mulVecLin)
  rw [h] at h1
  simp only [AlgHom.comp_apply] at h1 h2
  rw [h1,←h2]
  have hh:=congrArg (fun F=>F (ExteriorAlgebra.map P x)) (berezin_map_det T)
  rw [hd,one_smul] at hh
  exact hh
theorem x_linear_basis_formula (plus:Fin p→Bool) (i:PairSlot p):
    xLinear plus (basisVec i)=creation (-(pairJ (plusProjection plus (basisVec i))))+
      annihilation (dualOf (minusProjection plus (basisVec i))) := by
  rw [xLinear,linearOps_basis,plusProjection_basis,minusProjection_basis]
  by_cases h:plus i.1=true
  · simp only [h,if_true,pairJ_basis,neg_smul,neg_neg,map_zero]
    unfold xOp
    simp only [h,if_true,cOp]
    apply LinearMap.ext
    intro z
    simp [annihilation,creation_apply,map_smul,map_zero,smul_mul_assoc]
  · simp only [h,if_false,Bool.false_eq_true,map_zero,neg_zero,dualOf_basis]
    unfold xOp
    simp only [h,if_false,aOp]
    apply LinearMap.ext
    intro z
    simp [annihilation,creation_apply,map_zero]
theorem x_linear_formula (plus:Fin p→Bool) (v:PVec p):
    xLinear plus v=creation (-(pairJ (plusProjection plus v)))+
      annihilation (dualOf (minusProjection plus v)) := by
  have hv:=vec_basis_expand v
  rw [←hv]
  simp only [map_sum,map_smul,map_neg]
  have hc : creation (-(∑ i,v i • pairJ (plusProjection plus (basisVec i))))=
      ∑ i,v i • creation (-(pairJ (plusProjection plus (basisVec i)))) := by
    apply LinearMap.ext
    intro z
    simp [creation_apply,map_sum,map_smul,map_neg,Finset.sum_mul,smul_mul_assoc,Finset.sum_neg_distrib,neg_smul]
  have ha : annihilation (∑ i,v i • dualOf (minusProjection plus (basisVec i)))=
      ∑ i,v i • annihilation (dualOf (minusProjection plus (basisVec i))) := by
    unfold annihilation
    simp [map_sum,map_smul]
  rw [hc,ha,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [x_linear_basis_formula,smul_add]
theorem centered_X_covariant (plusP:Fin p→Bool) (plusQ:Fin q→Bool)
    (T:PVec p→ₗ[ℂ]PVec q) (S:PVec q→ₗ[ℂ]PVec p)
    (hc:∀ v,T (-(pairJ (plusProjection plusP (S v))))= -(pairJ (plusProjection plusQ v)))
    (ha:∀v,(dualOf (minusProjection plusQ v)).comp T=dualOf (minusProjection plusP (S v)))
    (v:PVec q) (x:PFock p):
    xLinear plusQ v (ExteriorAlgebra.map T x)=ExteriorAlgebra.map T (xLinear plusP (S v) x) := by
  rw [x_linear_formula,x_linear_formula]
  simp only [LinearMap.add_apply,map_add]
  congr 1
  · rw [creation_apply,creation_apply,map_mul,ExteriorAlgebra.map_apply_ι,hc]
  · rw [←ha,exterior_contr_map_general]
#print axioms berezin_map_det
#print axioms referenceBra_covariant
#print axioms x_linear_basis_formula
#print axioms x_linear_formula
#print axioms centered_X_covariant
end
end XuGap.ActualU2ReferenceCovariance
