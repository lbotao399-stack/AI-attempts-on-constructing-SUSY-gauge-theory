import ActualOldRetainedTwoWordMassMark432

noncomputable section
set_option maxHeartbeats 500000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Equiv Equiv.Perm
open scoped Matrix BigOperators

def massBasis432 {N:ℕ}(i:Fin N):Fin N→ℂ :=
  fun j=>if j=i then 1 else 0

def fourSourceTerm432 (r:ℕ)(A:OMat ((r+2)*2))
    (f g u v:Fin ((r+2)*2)→ℂ)(π:Equiv.Perm (Fin ((r+2)*2))):ℂ :=
  retainedPrefix432 r f g π *
    u (π (finProdFinEquiv ((1:Fin (r+2)),(0:Fin 2)))) *
    v (π (finProdFinEquiv ((1:Fin (r+2)),(1:Fin 2)))) *
    ∏j:Fin r,pairAt (r+2) A π j.succ.succ

theorem actual_ordered_four_firstPairs432 (r:ℕ)(A:OMat ((r+2)*2))
    (f g u v:Fin ((r+2)*2)→ℂ):
    orderedWord ((r+2)*2) 4 A ![f,g,u,v] =
      (∑π:Equiv.Perm (Fin ((r+2)*2)),fourSourceTerm432 r A f g u v π)/
        ((2:ℂ)^r*(Nat.factorial r:ℂ)) :=by
  have hn:(r+2)*2≠0:=by omega
  unfold orderedWord
  rw [dif_neg hn,if_pos (by omega:4≤(r+2)*2 ∧ ((r+2)*2-4)%2=0)]
  simp only [show ((r+2)*2-4)/2=r by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  unfold fourSourceTerm432 retainedPrefix432
  rw [Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ]
  have e0:(⟨0%((r+2)*2),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩:Fin ((r+2)*2))=
      finProdFinEquiv ((0:Fin (r+2)),(0:Fin 2)):=by apply Fin.ext;simp [finProdFinEquiv]
  have e1:(⟨1%((r+2)*2),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩:Fin ((r+2)*2))=
      finProdFinEquiv ((0:Fin (r+2)),(1:Fin 2)):=by
    apply Fin.ext;simp [finProdFinEquiv,Nat.mod_eq_of_lt (by omega:1<(r+2)*2)]
  have e2:(⟨2%((r+2)*2),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩:Fin ((r+2)*2))=
      finProdFinEquiv ((1:Fin (r+2)),(0:Fin 2)):=by
    apply Fin.ext;simp [finProdFinEquiv,Nat.mod_eq_of_lt (by omega:2<(r+2)*2)]
  have e3:(⟨3%((r+2)*2),Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩:Fin ((r+2)*2))=
      finProdFinEquiv ((1:Fin (r+2)),(1:Fin 2)):=by
    apply Fin.ext;simp [finProdFinEquiv,Nat.mod_eq_of_lt (by omega:3<(r+2)*2)]
  simp only [Fin.val_zero,Fin.val_one]
  rw [show (2:Fin 4).val=2 by decide,show (3:Fin 4).val=3 by decide,e0,e1,e2,e3]
  simp only [←mul_assoc]
  congr 1
  apply Fintype.prod_equiv (finCongr (show ((r+2)*2-4)/2=r by omega))
  intro j
  unfold pairAt
  have hj:j.val<r:=by have:=j.isLt;omega
  have h0:4+2*j.val<(r+2)*2:=by omega
  have h1:4+2*j.val+1<(r+2)*2:=by omega
  congr 2 <;> apply Fin.ext <;> simp [finProdFinEquiv,Nat.mod_eq_of_lt h0,Nat.mod_eq_of_lt h1] <;> omega

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_ordered_four_firstPairs432
