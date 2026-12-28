import XuGap.ActualU2OccupationCoordinateAction
import XuGap.ActualU2FieldExteriorRepresentation
namespace XuGap.ActualU2CompletePairOccupationAction
noncomputable section
open scoped BigOperators
open CliffordAlgebra ActualU2PairParticleHole ActualU2ExteriorCAR ActualU2PairWordDeletion ActualU2OccupationCoordinateAction
open ActualU2FieldExteriorRepresentation
variable {p:ℕ}
def fullPairSelection (L:List (Fin p)):List (PairSlot p):=L.flatMap fun a=>[(a,0),(a,1)]
def completeXPair (plus:Fin p→Bool) (a:Fin p):PEnd p:=chirSign (plus a) • (xOp plus (a,0)*xOp plus (a,1))
theorem complete_X_pair_plus (plus:Fin p→Bool) (a:Fin p) (h:plus a=true) (x:PFock p):
    completeXPair plus a x=creation (basisVec (a,0)) (creation (basisVec (a,1)) x) := by
  have h0:xOp plus (a,0)=cOp (a,1) := by simp [xOp,h,pairSign,partner,neg_one_smul]
  have h1:xOp plus (a,1)= -cOp (a,0) := by
    simp [xOp,h,pairSign,partner]
    exact neg_one_smul ℂ (cOp (p:=p) (a,0))
  unfold completeXPair
  rw [h0,h1]
  simp only [chirSign,h,if_true,one_smul,mul_neg,LinearMap.neg_apply,Module.End.mul_apply]
  have hh:=creation_anti (basisVec (a,1)) (basisVec (a,0))
  have he:=congrArg (fun F:PEnd p=>F x) hh
  change creation (basisVec (a,1)) (creation (basisVec (a,0)) x)+
    creation (basisVec (a,0)) (creation (basisVec (a,1)) x)=0 at he
  rw [map_neg]
  change -(creation (basisVec (a,1)) (creation (basisVec (a,0)) x))=_
  exact (eq_neg_of_add_eq_zero_right he).symm
theorem complete_X_pair_minus (plus:Fin p→Bool) (a:Fin p) (h:plus a=false) (x:PFock p):
    completeXPair plus a x=removePair a x := by
  have h0:xOp plus (a,0)=aOp (a,0) := by simp [xOp,h]
  have h1:xOp plus (a,1)=aOp (a,1) := by simp [xOp,h]
  unfold completeXPair
  rw [h0,h1]
  simp only [chirSign,h,Bool.false_eq_true,if_false,neg_one_smul,LinearMap.neg_apply,Module.End.mul_apply]
  rw [LinearMap.smul_apply,neg_one_smul,Module.End.mul_apply]
  change -(contractLeft (LinearMap.proj (a,0)) (contractLeft (LinearMap.proj (a,1)) x))=_
  unfold removePair
  rw [contractLeft_comm,neg_neg]
theorem fullPairSelection_append (L M:List (Fin p)):
    fullPairSelection (L++M)=fullPairSelection L++fullPairSelection M := by
  simp [fullPairSelection,List.flatMap_append]
theorem complete_plus_insert (plus:Fin p→Bool) (a:Fin p) (h:plus a=true) (L:List (Fin p)):
    completeXPair plus a (coordinateWord (fullPairSelection L))=
      coordinateWord (fullPairSelection (a::L)) := by
  rw [complete_X_pair_plus plus a h]
  simp [creation_apply,coordinateWord,fullPairSelection,mul_assoc]
theorem complete_minus_remove (plus:Fin p→Bool) (a:Fin p) (h:plus a=false) (L M:List (Fin p))
    (hl:a∉L) (hm:a∉M):
    completeXPair plus a (coordinateWord (fullPairSelection (L++a::M)))=
      coordinateWord (fullPairSelection (L++M)) := by
  rw [complete_X_pair_minus plus a h,fullPairSelection_append,fullPairSelection_append]
  change removePair a (coordinateWord (fullPairSelection L++(a,0)::(a,1)::fullPairSelection M))=_
  apply remove_pair_full_word
  · intro i hi
    obtain ⟨b,hb,hm⟩:=List.mem_flatMap.mp hi
    have he:i.1=b:=by rcases List.mem_cons.mp hm with h|h <;> simp_all
    exact fun h=>hl (he.symm.trans h ▸ hb)
  · intro hi
    obtain ⟨b,hb,hrow⟩:=List.mem_flatMap.mp hi
    have he:a=b:=by rcases List.mem_cons.mp hrow with h|h <;> simp_all
    exact hm (he.symm ▸ hb)
  · intro hi
    obtain ⟨b,hb,hrow⟩:=List.mem_flatMap.mp hi
    have he:a=b:=by rcases List.mem_cons.mp hrow with h|h <;> simp_all
    exact hm (he.symm ▸ hb)
#print axioms complete_X_pair_plus
#print axioms complete_X_pair_minus
#print axioms fullPairSelection_append
#print axioms complete_plus_insert
#print axioms complete_minus_remove
end
end XuGap.ActualU2CompletePairOccupationAction
