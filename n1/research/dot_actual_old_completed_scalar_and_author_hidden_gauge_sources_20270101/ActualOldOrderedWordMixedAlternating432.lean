import XuGap.ActualU2PfaffianCongruence

/-! Mixed actual k ordered linear source rows and r bilinear
pairs form one genuine multilinear map on their disjoint
actual slot list; antisymmetrize once. Source-only. -/
namespace XuGap.ActualOldOrderedWordMixed432
noncomputable section
open scoped BigOperators Matrix
open Finset Function
open ActualU2PfaffianCongruence
variable {V:Type*}[AddCommGroup V][Module ℂ V]

def sourceRowsMultilinear432 (k:ℕ)(f:Fin k→V→ₗ[ℂ] ℂ):
    MultilinearMap ℂ (fun _ : Fin k=>V) ℂ where
  toFun v:=∏i:Fin k,f i (v i)
  map_update_add' v i x y:=by
    classical
    have aux(z:V):(∏j:Fin k,f j (Function.update v i z j))=
        f i z*∏j∈(univ:Finset (Fin k)).erase i,f j (v j):=by
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [aux,aux,aux,map_add,add_mul]
  map_update_smul' v i c x:=by
    classical
    have aux(z:V):(∏j:Fin k,f j (Function.update v i z j))=
        f i z*∏j∈(univ:Finset (Fin k)).erase i,f j (v j):=by
      rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [aux,aux,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

def mixedMultilinear432(k r:ℕ)(f:Fin k→V→ₗ[ℂ] ℂ)
    (B:V→ₗ[ℂ] V→ₗ[ℂ] ℂ):
    MultilinearMap ℂ (fun _ : Sum (Fin k) (Fin r×Fin 2)=>V) ℂ where
  toFun v:=sourceRowsMultilinear432 k f (fun i=>v (.inl i))*
    pairedMultilinear r B (fun i=>v (.inr i))
  map_update_add' v i x y:=by
    classical
    cases i with
    | inl j=>
      have hl(z:V):(fun i:Fin k=>Function.update v (.inl j) z (.inl i))=
          Function.update (fun i:Fin k=>v (.inl i)) j z:=by
        funext i
        by_cases h:i=j <;> simp [Function.update_apply,h]
      have hr(z:V):(fun i:Fin r×Fin 2=>Function.update v (.inl j) z (.inr i))=
          fun i=>v (.inr i):=by funext i;simp
      simp only [hl,hr,MultilinearMap.map_update_add,add_mul]
    | inr j=>
      have hl(z:V):(fun i:Fin k=>Function.update v (.inr j) z (.inl i))=
          fun i=>v (.inl i):=by funext i;simp
      have hr(z:V):(fun i:Fin r×Fin 2=>Function.update v (.inr j) z (.inr i))=
          Function.update (fun i:Fin r×Fin 2=>v (.inr i)) j z:=by
        funext i
        by_cases h:i=j <;> simp [Function.update_apply,h]
      simp only [hl,hr,MultilinearMap.map_update_add,mul_add]
  map_update_smul' v i c x:=by
    classical
    cases i with
    | inl j=>
      have hl(z:V):(fun i:Fin k=>Function.update v (.inl j) z (.inl i))=
          Function.update (fun i:Fin k=>v (.inl i)) j z:=by
        funext i
        by_cases h:i=j <;> simp [Function.update_apply,h]
      have hr(z:V):(fun i:Fin r×Fin 2=>Function.update v (.inl j) z (.inr i))=
          fun i=>v (.inr i):=by funext i;simp
      simp only [hl,hr,MultilinearMap.map_update_smul,smul_eq_mul,mul_assoc]
    | inr j=>
      have hl(z:V):(fun i:Fin k=>Function.update v (.inr j) z (.inl i))=
          fun i=>v (.inl i):=by funext i;simp
      have hr(z:V):(fun i:Fin r×Fin 2=>Function.update v (.inr j) z (.inr i))=
          Function.update (fun i:Fin r×Fin 2=>v (.inr i)) j z:=by
        funext i
        by_cases h:i=j <;> simp [Function.update_apply,h]
      simp only [hl,hr,MultilinearMap.map_update_smul,smul_eq_mul]
      ring

def mixedSlotEquiv432(k r:ℕ):Sum (Fin k) (Fin r×Fin 2)≃Fin (k+r*2):=
  (Equiv.sumCongr (Equiv.refl (Fin k)) finProdFinEquiv).trans finSumFinEquiv

def mixedAlternating432(k r:ℕ)(f:Fin k→V→ₗ[ℂ] ℂ)
    (B:V→ₗ[ℂ] V→ₗ[ℂ] ℂ):
    V [⋀^Fin (k+r*2)]→ₗ[ℂ] ℂ:=
  ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹ •
    MultilinearMap.alternatization ((mixedMultilinear432 k r f B).domDomCongr (mixedSlotEquiv432 k r))

theorem mixedAlternatingApply432(k r:ℕ)(f:Fin k→V→ₗ[ℂ] ℂ)
    (B:V→ₗ[ℂ] V→ₗ[ℂ] ℂ)(v:Fin (k+r*2)→V):
    mixedAlternating432 k r f B v=
      ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*
      ∑π:Equiv.Perm (Fin (k+r*2)),((Equiv.Perm.sign π:ℤ):ℂ)*
        (∏j:Fin k,f j (v (π (mixedSlotEquiv432 k r (.inl j)))))*
        ∏j:Fin r,B (v (π (mixedSlotEquiv432 k r (.inr (j,0)))))
                    (v (π (mixedSlotEquiv432 k r (.inr (j,1))))) :=by
  simp only [mixedAlternating432,AlternatingMap.smul_apply,MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply,mixedMultilinear432,sourceRowsMultilinear432,
    pairedMultilinear,MultilinearMap.coe_mk,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  simp [Units.smul_def,zsmul_eq_mul,mul_assoc]

end
end XuGap.ActualOldOrderedWordMixed432
