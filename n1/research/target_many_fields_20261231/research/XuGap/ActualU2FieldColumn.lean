import XuGap.ActualU2FieldExteriorRepresentation
import Mathlib.Tactic.FinCases
namespace XuGap.ActualU2FieldColumn
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2LinearParticleHole ActualU2FieldExteriorRepresentation
variable {p:ℕ}
theorem partner_partner (i:PairSlot p):partner (partner i)=i := by
  rcases i with ⟨a,b⟩
  fin_cases b <;> simp [partner]
theorem pairSign_partner (i:PairSlot p):pairSign (partner i).2= -pairSign i.2 := by
  rcases i with ⟨a,b⟩
  fin_cases b <;> norm_num [pairSign,partner]
theorem contactB_basis_proj (plus:Fin p→Bool) (i:PairSlot p) :
    contactB plus (basisVec i)=(chirSign (plus i.1)*pairSign i.2) • LinearMap.proj (partner i) := by
  simp [contactB,basisVec,Pi.single_apply,ite_smul]
theorem dualVector_proj (i:PairSlot p) : dualVector (LinearMap.proj i:Module.Dual ℂ (PVec p))=basisVec i := by
  funext j
  change basisVec j i=basisVec i j
  simp [basisVec,Pi.single_apply,eq_comm]
theorem yDual_proj (plus:Fin p→Bool) (i:PairSlot p):
    yDual plus (LinearMap.proj i)=yOp plus i := by
  change linearOps (yOp plus) (dualVector (LinearMap.proj i))=_
  rw [dualVector_proj,linearOps_basis]
theorem field_column_exact (plus:Fin p→Bool) (i:PairSlot p) :
    fieldLinear plus (basisVec i)=aOp i+pairSign i.2 • cOp (partner i) := by
  change linearOps (xOp plus) (basisVec i)-yDual plus (contactB plus (basisVec i))=_
  rw [linearOps_basis,contactB_basis_proj,map_smul,yDual_proj]
  by_cases h:plus i.1=true
  · have hh : plus (partner i).1=true := h
    simp only [xOp,yOp,h,hh,if_true,chirSign,one_mul,partner_partner,pairSign_partner,smul_smul,mul_neg,pairSign_sq,neg_one_smul]
    abel
  · have hh : ¬plus (partner i).1=true := h
    simp only [xOp,yOp,h,hh,Bool.false_eq_true,if_false,chirSign]
    rw [←smul_smul,neg_one_smul,sub_neg_eq_add]
#print axioms partner_partner
#print axioms pairSign_partner
#print axioms contactB_basis_proj
#print axioms dualVector_proj
#print axioms yDual_proj
#print axioms field_column_exact
end
end XuGap.ActualU2FieldColumn
