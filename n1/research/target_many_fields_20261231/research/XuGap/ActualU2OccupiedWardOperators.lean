import XuGap.ActualU2PhysicalTopFunctional
namespace XuGap.ActualU2OccupiedWardOperators
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation ActualU2FieldColumn
open ActualU2ExteriorCAR ActualU2PhysicalTopFunctional
variable {p:ℕ}
def plusProjection (plus:Fin p→Bool):PVec p→ₗ[ℂ]PVec p where
  toFun v i:=if plus i.1 then v i else 0
  map_add' v w:=by funext i; by_cases h:plus i.1=true <;> simp [h]
  map_smul' c v:=by funext i; by_cases h:plus i.1=true <;> simp [h]
def minusProjection (plus:Fin p→Bool):PVec p→ₗ[ℂ]PVec p := LinearMap.id-plusProjection plus
theorem plusProjection_basis (plus:Fin p→Bool) (i:PairSlot p):
    plusProjection plus (basisVec i)=if plus i.1 then basisVec i else 0 := by
  funext j
  change (if plus j.1 then basisVec i j else 0)=_
  by_cases h:i=j
  · subst j
    split_ifs <;> rfl
  · by_cases hi:plus i.1=true <;> simp [basisVec,Pi.single_apply,Ne.symm h,h,hi]
theorem minusProjection_basis (plus:Fin p→Bool) (i:PairSlot p):
    minusProjection plus (basisVec i)=if plus i.1 then 0 else basisVec i := by
  unfold minusProjection
  rw [LinearMap.sub_apply,LinearMap.id_apply,plusProjection_basis]
  split_ifs <;> simp
theorem dualVector_dualOf (v:PVec p):dualVector (dualOf v)=v := by
  funext i
  change (∑ j,v j • LinearMap.proj j) (basisVec i)=_
  simp [LinearMap.sum_apply,LinearMap.smul_apply,basisVec,Pi.single_apply,mul_ite,eq_comm]
theorem yDual_dualOf (plus:Fin p→Bool) (v:PVec p):yDual plus (dualOf v)=yLinear plus v := by
  unfold yDual
  rw [LinearMap.comp_apply,dualVector_dualOf]
theorem y_linear_basis_formula (plus:Fin p→Bool) (i:PairSlot p):
    yLinear plus (basisVec i)=annihilation (dualOf (-(pairJ (plusProjection plus (basisVec i)))))+
      creation (minusProjection plus (basisVec i)) := by
  rw [yLinear,linearOps_basis,plusProjection_basis,minusProjection_basis]
  by_cases h:plus i.1=true
  · simp only [h,if_true,pairJ_basis,neg_smul,neg_neg,map_smul,dualOf_basis]
    unfold yOp
    simp only [h,if_true,aOp]
    apply LinearMap.ext
    intro z
    simp [annihilation,creation_apply,map_smul,map_zero]
  · simp only [h,if_false,Bool.false_eq_true,map_zero,neg_zero]
    unfold yOp
    simp only [h,if_false,Bool.false_eq_true,cOp]
    apply LinearMap.ext
    intro z
    simp [annihilation,creation_apply,map_zero]
theorem y_linear_formula (plus:Fin p→Bool) (v:PVec p):
    yLinear plus v=annihilation (dualOf (-(pairJ (plusProjection plus v))))+
      creation (minusProjection plus v) := by
  have hv:=vec_basis_expand v
  rw [←hv]
  simp only [map_sum,map_smul,map_neg]
  have ha : annihilation (-(∑ i,v i • dualOf (pairJ (plusProjection plus (basisVec i)))))=
      ∑ i,v i • annihilation (dualOf (-(pairJ (plusProjection plus (basisVec i))))) := by
    unfold annihilation
    simp [map_sum,map_smul,map_neg,Finset.sum_neg_distrib,neg_smul]
  have hc : creation (∑ i,v i • minusProjection plus (basisVec i))=
      ∑ i,v i • creation (minusProjection plus (basisVec i)) := by
    apply LinearMap.ext
    intro z
    simp [creation_apply,map_sum,map_smul,Finset.sum_mul,smul_mul_assoc]
  rw [ha,hc,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [y_linear_basis_formula,smul_add]

-- Pure occupied-word Ward algebra under exact supplied projector identities;
-- no spectral inverse, rank or mass condition.
theorem occupied_y_field (plus:Fin p→Bool) (P Pb Q Qb A: PVec p→ₗ[ℂ]PVec p) (ψ:PFock p)
    (hC:∀ v,creation (P v) ψ=0)
    (hA:∀ v,annihilation (dualOf (Qb v)) ψ=0)
    (hpart:∀ v,P v+Q v=v)
    (hbpart:∀ v,Pb v+Qb v=v)
    (h1:∀ v,Pb (A v)=Pb (-(pairJ (plusProjection plus v))))
    (h2:∀ v,Q (-(pairJ (A v)))=Q (minusProjection plus v)):
    ∀ v,yDual plus (dualOf v) ψ=fieldLinear plus (A v) ψ := by
  have hc (v:PVec p):creation v ψ=creation (Q v) ψ := by
    conv_lhs => rw [←hpart v]
    -- use exact linearity of creation in its generator
    simp only [creation_apply,map_add,add_mul]
    have h:=hC v
    rw [creation_apply] at h
    rw [h,zero_add]
  have ha (v:PVec p):annihilation (dualOf v) ψ=annihilation (dualOf (Pb v)) ψ := by
    conv_lhs => rw [←hbpart v,map_add]
    unfold annihilation
    rw [map_add,LinearMap.add_apply]
    have h:=hA v
    unfold annihilation at h
    rw [h,add_zero]
  intro v
  rw [yDual_dualOf,y_linear_formula,field_linear_formula]
  simp only [LinearMap.add_apply]
  rw [ha (-(pairJ (plusProjection plus v))),ha (A v),hc (minusProjection plus v),hc (-(pairJ (A v))),h1,h2]
#print axioms plusProjection_basis
#print axioms minusProjection_basis
#print axioms dualVector_dualOf
#print axioms yDual_dualOf
#print axioms y_linear_basis_formula
#print axioms y_linear_formula
#print axioms occupied_y_field
end
end XuGap.ActualU2OccupiedWardOperators
