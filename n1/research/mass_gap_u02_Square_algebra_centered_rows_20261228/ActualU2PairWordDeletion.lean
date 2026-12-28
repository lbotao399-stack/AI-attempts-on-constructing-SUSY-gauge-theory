import XuGap.ActualU2FinitePairWickInverse
namespace XuGap.ActualU2PairWordDeletion
noncomputable section
open CliffordAlgebra ActualU2PairParticleHole ActualU2SinglePairWick ActualU2FinitePairWick ActualU2FinitePairWickInverse
open scoped BigOperators
variable {p:ℕ}
def coordinateWord (L:List (PairSlot p)):PFock p := (L.map (fun i=>ExteriorAlgebra.ι ℂ (basisVec i))).prod
def removePair (a:Fin p) (x:PFock p):PFock p :=
  contractLeft (LinearMap.proj (a,1)) (contractLeft (LinearMap.proj (a,0)) x)
theorem coordinate_contract_zero (i:PairSlot p) (L:List (PairSlot p)) (h:i∉L):
    contractLeft (LinearMap.proj i) (coordinateWord L)=0 := by
  induction L with
  | nil => simp [coordinateWord]
  | cons j L ih =>
    have hji:j≠i:=fun h0=>h (by simp [h0])
    have hi:i∉L:=fun hm=>h (List.mem_cons_of_mem _ hm)
    change contractLeft (LinearMap.proj i) (ExteriorAlgebra.ι ℂ (basisVec j)*coordinateWord L)=0
    rw [contractLeft_ι_mul,ih hi]
    simp [basisVec,Pi.single_apply,hji,Ne.symm hji]
theorem removePair_prefix (a:Fin p) (L:List (PairSlot p)) (h:∀ i∈L,i.1≠a) (x:PFock p):
    removePair a (coordinateWord L*x)=coordinateWord L*removePair a x := by
  induction L with
  | nil => simp [coordinateWord]
  | cons i L ih =>
    change removePair a ((ExteriorAlgebra.ι ℂ (basisVec i)*coordinateWord L)*x)=_
    rw [mul_assoc]
    unfold removePair
    rw [paired_contract_create]
    have h0:i≠(a,0):=fun he=>h i List.mem_cons_self (congrArg Prod.fst he)
    have h1:i≠(a,1):=fun he=>h i List.mem_cons_self (congrArg Prod.fst he)
    have hi0:(LinearMap.proj (a,0):Module.Dual ℂ (PVec p)) (basisVec i)=0 := by simp [basisVec,Pi.single_apply,h0,Ne.symm h0]
    have hi1:(LinearMap.proj (a,1):Module.Dual ℂ (PVec p)) (basisVec i)=0 := by simp [basisVec,Pi.single_apply,h1,Ne.symm h1]
    rw [hi0,hi1,zero_smul,zero_smul,sub_zero,zero_add]
    have hh:=ih (fun j hj=>h j (List.mem_cons_of_mem _ hj))
    change contractLeft (LinearMap.proj (a,1)) (contractLeft (LinearMap.proj (a,0)) (coordinateWord L*x))=
      coordinateWord L*contractLeft (LinearMap.proj (a,1)) (contractLeft (LinearMap.proj (a,0)) x) at hh
    rw [hh,←mul_assoc]
    rfl
theorem removePair_adjacent (a:Fin p) (L:List (PairSlot p))
    (h0:(a,0)∉L) (h1:(a,1)∉L):
    removePair a (coordinateWord ((a,0)::(a,1)::L))=coordinateWord L := by
  unfold removePair
  change contractLeft (LinearMap.proj (a,1))
    (contractLeft (LinearMap.proj (a,0)) (ExteriorAlgebra.ι ℂ (basisVec (a,0))*
      (ExteriorAlgebra.ι ℂ (basisVec (a,1))*coordinateWord L)))=_
  rw [contractLeft_ι_mul,contractLeft_ι_mul,coordinate_contract_zero _ _ h0]
  simp only [basisVec,LinearMap.proj_apply,Pi.single_apply,Prod.mk.injEq,Fin.zero_ne_one,
    and_false,if_false,if_true,zero_smul,mul_zero,sub_zero,one_smul]
  rw [contractLeft_ι_mul,coordinate_contract_zero _ _ h1]
  simp [Pi.single_apply]
theorem coordinateWord_append (L M:List (PairSlot p)):coordinateWord (L++M)=coordinateWord L*coordinateWord M := by
  simp [coordinateWord,List.map_append,List.prod_append]
theorem remove_pair_full_word (a:Fin p) (L M:List (PairSlot p)) (h:∀i∈L,i.1≠a)
    (h0:(a,0)∉M) (h1:(a,1)∉M):
    removePair a (coordinateWord (L++(a,0)::(a,1)::M))=coordinateWord (L++M) := by
  rw [coordinateWord_append,removePair_prefix a L h,removePair_adjacent a M h0 h1,coordinateWord_append]
theorem inverse_pair_full_word (b:ℂ) (a:Fin p) (L M:List (PairSlot p)) (h:∀i∈L,i.1≠a)
    (h0:(a,0)∉M) (h1:(a,1)∉M):
    invertPair (b,LinearMap.proj (a,0),LinearMap.proj (a,1)) (coordinateWord (L++(a,0)::(a,1)::M))=
      coordinateWord (L++(a,0)::(a,1)::M)+b • coordinateWord (L++M) := by
  change _+b • removePair a (coordinateWord (L++(a,0)::(a,1)::M))=_
  rw [remove_pair_full_word a L M h h0 h1]
theorem inverse_pair_missing_word (b:ℂ) (a:Fin p) (L:List (PairSlot p))
    (h:(a,0)∉L ∨ (a,1)∉L):
    invertPair (b,LinearMap.proj (a,0),LinearMap.proj (a,1)) (coordinateWord L)=coordinateWord L := by
  unfold invertPair
  rcases h with h|h
  · rw [coordinate_contract_zero _ _ h,map_zero,smul_zero,add_zero]
  · rw [contractLeft_comm,coordinate_contract_zero _ _ h,map_zero,neg_zero,smul_zero,add_zero]
#print axioms coordinate_contract_zero
#print axioms removePair_prefix
#print axioms removePair_adjacent
#print axioms coordinateWord_append
#print axioms remove_pair_full_word
#print axioms inverse_pair_full_word
#print axioms inverse_pair_missing_word
end
end XuGap.ActualU2PairWordDeletion
