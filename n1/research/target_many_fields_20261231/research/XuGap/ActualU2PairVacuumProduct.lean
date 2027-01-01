import XuGap.ActualU2PhysicalTopFunctional
import XuGap.ActualU2ExteriorDerivation
namespace XuGap.ActualU2PairVacuumProduct
noncomputable section
open scoped BigOperators
open ActualU2PairParticleHole ActualU2FieldExteriorRepresentation ActualU2FieldColumn ActualU2ExteriorDerivation
open ActualU2ExteriorCAR
open CliffordAlgebra
variable {p:ℕ}
def vacuumFactor (a:Fin p):PFock p:=1-ExteriorAlgebra.ι ℂ (basisVec (a,0))*ExteriorAlgebra.ι ℂ (basisVec (a,1))
def pairWord (plus:Fin p→Bool) (a:Fin p):PEnd p :=
    fieldLinear plus (basisVec (a,1))*fieldLinear plus (basisVec (a,0))
theorem field_zero_bit (plus:Fin p→Bool) (a:Fin p) :
    fieldLinear plus (basisVec (a,0))=aOp (a,0)+cOp (a,1) := by
  rw [field_column_exact]
  simp [partner,pairSign]
theorem field_one_bit (plus:Fin p→Bool) (a:Fin p) :
    fieldLinear plus (basisVec (a,1))=aOp (a,1)-cOp (a,0) := by
  rw [field_column_exact]
  simp [partner,pairSign,sub_eq_add_neg]
  exact neg_one_smul ℂ (cOp (a,0))
theorem pair_word_on_empty (plus:Fin p→Bool) (a:Fin p) (x:PFock p)
    (h0:aOp (a,0) x=0) (h1:aOp (a,1) x=0) :
    pairWord plus a x=vacuumFactor a*x := by
  unfold pairWord
  rw [field_one_bit,field_zero_bit,Module.End.mul_apply,LinearMap.add_apply,h0,zero_add,LinearMap.sub_apply]
  have hc:=ca_anti (a,1) (a,1)
  rw [if_pos rfl,one_smul] at hc
  have hh:=congrArg (fun F:PEnd p=>F x) hc
  change cOp (a,1) (aOp (a,1) x)+aOp (a,1) (cOp (a,1) x)=x at hh
  rw [h1,map_zero,zero_add] at hh
  rw [hh]
  change x-ExteriorAlgebra.ι ℂ (basisVec (a,0))*(ExteriorAlgebra.ι ℂ (basisVec (a,1))*x)=_
  unfold vacuumFactor
  rw [sub_mul,one_mul,mul_assoc]
theorem annihilation_other_vacuumFactor (a b:Fin p) (k:Fin 2) (h:a≠b) :
    aOp (a,k) (vacuumFactor b)=0 := by
  have h0 : (LinearMap.proj (a,k):Module.Dual ℂ (PVec p)) (basisVec (b,0))=0 := by
    simp [basisVec,Pi.single_apply,h,Ne.symm h]
  have h1 : (LinearMap.proj (a,k):Module.Dual ℂ (PVec p)) (basisVec (b,1))=0 := by
    simp [basisVec,Pi.single_apply,h,Ne.symm h]
  unfold aOp vacuumFactor
  simp only [map_sub,annihilation_apply,contractLeft_one,contractLeft_ι_mul,contractLeft_ι,h0,h1,zero_smul,map_zero,mul_zero,sub_zero,zero_sub,neg_zero]
theorem annihilation_outside_vacuum_product (a:Fin p) (k:Fin 2) (L:List (Fin p)) (h:a∉L) :
    aOp (a,k) (L.map vacuumFactor).prod=0 := by
  induction L with
  | nil => simp [aOp,annihilation_apply,contractLeft_one]
  | cons b L ih =>
    have h1 : a≠b:=fun he=>h (by rw [he]; exact List.mem_cons_self)
    have h2:a∉L:=fun hm=>h (List.mem_cons_of_mem _ hm)
    simp only [List.map_cons,List.prod_cons]
    unfold aOp
    rw [annihilation_apply,contract_product]
    change aOp (a,k) (vacuumFactor b)*(List.map vacuumFactor L).prod+
      involute (vacuumFactor b)*aOp (a,k) (List.map vacuumFactor L).prod=0
    rw [annihilation_other_vacuumFactor a b k h1,ih h2,zero_mul,mul_zero,add_zero]
theorem actual_pair_vacuum_product (plus:Fin p→Bool) (L:List (Fin p)) (h:L.Nodup):
    (L.map (pairWord plus)).prod (1:PFock p)=(L.map vacuumFactor).prod := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have hh:=List.nodup_cons.mp h
    simp only [List.map_cons,List.prod_cons,Module.End.mul_apply,ih hh.2]
    exact pair_word_on_empty plus a _ (annihilation_outside_vacuum_product a 0 L hh.1)
      (annihilation_outside_vacuum_product a 1 L hh.1)
#print axioms field_zero_bit
#print axioms field_one_bit
#print axioms pair_word_on_empty
#print axioms annihilation_other_vacuumFactor
#print axioms annihilation_outside_vacuum_product
#print axioms actual_pair_vacuum_product
end
end XuGap.ActualU2PairVacuumProduct
