import XuGap.ActualU2FieldColumn
import XuGap.ActualU2BerezinAnnihilation
import XuGap.ActualU2ActualParticleHoleWick
namespace XuGap.ActualU2PhysicalTopFunctional
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation
open ActualU2FieldColumn ActualU2ExteriorCAR ActualU2ActualParticleHoleWick
open CliffordAlgebra
variable {p K:ℕ}
def pairJ : PVec p→ₗ[ℂ]PVec p where
  toFun v i:=pairSign i.2*v (partner i)
  map_add' v w:=by funext i; simp [mul_add]
  map_smul' c v:=by funext i; simp [mul_assoc,mul_comm,mul_left_comm]
def dualOf : PVec p→ₗ[ℂ]Module.Dual ℂ (PVec p) where
  toFun v:=∑ i,v i • LinearMap.proj i
  map_add' v w:=by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c v:=by rw [Finset.smul_sum]; simp [smul_smul]
theorem pairJ_square (v:PVec p):pairJ (pairJ v)= -v := by
  funext i
  change pairSign i.2*(pairSign (partner i).2*v (partner (partner i)))= -v i
  rw [pairSign_partner,partner_partner,←mul_assoc,mul_neg,pairSign_sq,neg_one_mul]
theorem pairJ_basis (i:PairSlot p):pairJ (basisVec i)=(-pairSign i.2) • basisVec (partner i) := by
  funext j
  change pairSign j.2 * basisVec i (partner j)=(-pairSign i.2)*basisVec (partner i) j
  by_cases h:j=partner i
  · subst j
    rw [partner_partner,pairSign_partner]
    simp [basisVec,Pi.single_apply]
  · have hh:partner j≠i := by
      intro he
      have ht:=congrArg partner he
      rw [partner_partner] at ht
      exact h ht
    simp [basisVec,Pi.single_apply,h,hh]
theorem dualOf_basis (i:PairSlot p):dualOf (basisVec i)=LinearMap.proj i := by
  simp [dualOf,basisVec,Pi.single_apply,ite_smul]
theorem field_linear_formula (plus:Fin p→Bool) (v:PVec p):
    fieldLinear plus v=annihilation (dualOf v)+creation (-(pairJ v)) := by
  have hv:=vec_basis_expand v
  rw [←hv]
  simp only [map_sum,map_smul,map_neg]
  -- creation is linear in its vector, annihilation linear in the dual.
  -- Expand both vector sums on the actual coordinate basis.
  have ha : annihilation (∑ i,v i • dualOf (basisVec i))=∑ i,v i • annihilation (dualOf (basisVec i)) := by
    unfold annihilation
    simp [map_sum,map_smul]
  have hc : creation (-(∑ i,v i • pairJ (basisVec i)))=∑ i,v i • creation (-(pairJ (basisVec i))) := by
    apply LinearMap.ext
    intro z
    simp [creation_apply,map_sum,map_smul,map_neg,Finset.sum_mul,smul_mul_assoc,Finset.sum_neg_distrib]
  rw [ha,hc,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [field_column_exact,dualOf_basis,pairJ_basis,neg_smul,neg_neg]
  change v i • (aOp i + pairSign i.2 • cOp (partner i))=
    v i • aOp i+v i • creation (pairSign i.2 • basisVec (partner i))
  rw [smul_add]
  congr 2
  apply LinearMap.ext
  intro z
  simp [creation_apply,cOp,smul_mul_assoc]
theorem field_linear_J (plus:Fin p→Bool) (v:PVec p):
    fieldLinear plus (pairJ v)=annihilation (dualOf (pairJ v))+creation v := by
  rw [field_linear_formula,pairJ_square,neg_neg]
def topPairExterior (p:ℕ):PFock p :=
    ExteriorAlgebra.ιMulti ℂ (p*2) (fun j=>basisVec (finProdFinEquiv.symm j))
def topFunctional (plus:Fin p→Bool) (e:Fin K≃ActualU2ReferenceBra.PlusSlot plus):
    PFock p→ₗ[ℂ]ℂ :=
    (pairedReferenceBra plus e).comp (fieldExterior plus (reverse (topPairExterior p)))
theorem top_wedge_generator_zero (v:PVec p):
    ExteriorAlgebra.ι ℂ v * topPairExterior p=0 := by
  unfold topPairExterior
  let w:Fin (p*2+1)→PVec p:=Fin.cons v (fun j:Fin (p*2)=>basisVec (finProdFinEquiv.symm j))
  have hw:ExteriorAlgebra.ιMulti ℂ (p*2+1) w=ExteriorAlgebra.ι ℂ v *
    ExteriorAlgebra.ιMulti ℂ (p*2) (fun j=>basisVec (finProdFinEquiv.symm j)) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply]
    simp [w,Matrix.vecTail,Function.comp_def]
  rw [←hw]
  apply AlternatingMap.map_linearDependent
  intro h
  have hh:=h.fintype_card_le_finrank
  simp [PVec,PairSlot,Module.finrank_fintype_fun_eq_card] at hh
theorem topFunctional_ann_field (plus:Fin p→Bool) (e:Fin K≃ActualU2ReferenceBra.PlusSlot plus)
    (v:PVec p) (z:PFock p):
    topFunctional plus e (fieldLinear plus v z)=0 := by
  change pairedReferenceBra plus e (fieldExterior plus (reverse (topPairExterior p)) (fieldLinear plus v z))=0
  rw [←show fieldExterior plus (ExteriorAlgebra.ι ℂ v)=fieldLinear plus v from by simp [fieldExterior],
    ←Module.End.mul_apply,←map_mul]
  have hh:=congrArg reverse (top_wedge_generator_zero (p:=p) v)
  rw [reverse.map_mul,reverse_ι,map_zero] at hh
  rw [hh,map_zero,LinearMap.zero_apply,map_zero]
theorem topFunctional_pair_recursion (plus:Fin p→Bool) (e:Fin K≃ActualU2ReferenceBra.PlusSlot plus)
    (v:PVec p) (z:PFock p):
    topFunctional plus e (creation v z)= -(topFunctional plus e (annihilation (dualOf (pairJ v)) z)) := by
  have hh:=topFunctional_ann_field plus e (pairJ v) z
  rw [field_linear_J,LinearMap.add_apply,map_add] at hh
  exact eq_neg_of_add_eq_zero_right hh
#print axioms pairJ_square
#print axioms pairJ_basis
#print axioms dualOf_basis
#print axioms field_linear_formula
#print axioms field_linear_J
#print axioms top_wedge_generator_zero
#print axioms topFunctional_ann_field
#print axioms topFunctional_pair_recursion
end
end XuGap.ActualU2PhysicalTopFunctional
