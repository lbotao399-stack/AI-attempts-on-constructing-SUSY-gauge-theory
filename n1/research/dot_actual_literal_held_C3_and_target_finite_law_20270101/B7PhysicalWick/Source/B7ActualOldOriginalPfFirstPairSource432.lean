import B7ActualOldOriginalPfFirstPairAntisym432

/-! First marked pair represents exactly the original ordered two-field
source, including its 2! antisymmetry factor and original orientation. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Equiv Equiv.Perm
open scoped Matrix BigOperators

theorem product_erase_zero_succ {r:ℕ}(f:Fin (r+1)→ℂ):
    (∏j∈Finset.univ.erase (0:Fin (r+1)),f j)=∏j:Fin r,f j.succ:=by
  classical
  symm
  apply Finset.prod_bij (fun j _=>j.succ)
  · intro j _;simp
  · intro a _ b _ h;exact Fin.succ_injective _ h
  · intro j hj
    obtain ⟨k,hk⟩:=Fin.exists_succ_eq_of_ne_zero (Finset.ne_of_mem_erase hj)
    exact ⟨k,Finset.mem_univ _,hk⟩
  · intro j _;rfl

theorem actual_ordered_two_firstPair (r:ℕ)(A:OMat ((r+1)*2))(f g:Fin ((r+1)*2)→ℂ):
    orderedWord ((r+1)*2) 2 A ![f,g]=
      (∑π:Equiv.Perm (Fin ((r+1)*2)),firstPairSourceTerm r A f g π)/((2:ℂ)^r*(Nat.factorial r:ℂ)):=by
  have hn:(r+1)*2≠0:=by omega
  unfold orderedWord
  rw [dif_neg hn,if_pos (by omega:2≤(r+1)*2 ∧ ((r+1)*2-2)%2=0)]
  simp only [show ((r+1)*2-2)/2=r by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  unfold firstPairSourceTerm
  rw [product_erase_zero_succ,Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  have e0:(⟨0%((r+1)*2),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩:Fin ((r+1)*2))=
      finProdFinEquiv ((0:Fin (r+1)),(0:Fin 2)):=by apply Fin.ext;simp [finProdFinEquiv]
  have e1:(⟨1%((r+1)*2),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩:Fin ((r+1)*2))=
      finProdFinEquiv ((0:Fin (r+1)),(1:Fin 2)):=by
    apply Fin.ext;simp [finProdFinEquiv,Nat.mod_eq_of_lt (by omega:1<(r+1)*2)]
  simp only [Fin.val_zero,Fin.val_one]
  rw [e0,e1]
  rw [←mul_assoc]
  congr 1
  apply Fintype.prod_equiv (finCongr (show ((r+1)*2-2)/2=r by omega))
  intro j
  unfold pairAt
  have hj:j.val<r:=by have:=j.isLt;omega
  have h0:2+2*j.val<(r+1)*2:=by omega
  have h1:2+2*j.val+1<(r+1)*2:=by omega
  congr 2 <;> apply Fin.ext <;> simp [finProdFinEquiv,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] <;> omega
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_firstPair_rankTwo_sum
#print axioms B7ActualOldOriginalObsGauge.actual_ordered_two_firstPair
