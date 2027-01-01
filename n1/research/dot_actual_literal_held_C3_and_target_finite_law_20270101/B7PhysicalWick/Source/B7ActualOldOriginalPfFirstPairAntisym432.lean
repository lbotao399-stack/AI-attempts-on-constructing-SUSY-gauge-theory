import B7ActualOldOriginalPfPairSourceSymmetry432

/-! First marked pair represents exactly the original ordered two-field
source, including its 2! antisymmetry factor and original orientation. -/
noncomputable section
set_option maxHeartbeats 40000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Equiv Equiv.Perm
open scoped Matrix BigOperators

def firstPairSourceTerm (r:ℕ)(A:OMat ((r+1)*2))(f g:Fin ((r+1)*2)→ℂ)(π:Equiv.Perm (Fin ((r+1)*2))):ℂ:=
  ((sign π:ℤ):ℂ)*f (π (finProdFinEquiv ((0:Fin (r+1)),(0:Fin 2))))*
    g (π (finProdFinEquiv ((0:Fin (r+1)),(1:Fin 2))))*
    ∏j∈Finset.univ.erase (0:Fin (r+1)),pairAt (r+1) A π j

def firstPairFlip (r:ℕ):Equiv.Perm (Fin ((r+1)*2)):=
  Equiv.swap (finProdFinEquiv ((0:Fin (r+1)),(0:Fin 2))) (finProdFinEquiv ((0:Fin (r+1)),(1:Fin 2)))

theorem firstPairFlip_sign (r:ℕ):sign (firstPairFlip r)= -1:=by
  unfold firstPairFlip
  exact sign_swap ((finProdFinEquiv : Fin (r+1)×Fin 2≃Fin ((r+1)*2)).injective.ne (by intro h; exact (by decide : (0:Fin 2)≠1) (congrArg Prod.snd h)))

theorem firstPairFlip_fixes_other (r:ℕ)(j:Fin (r+1))(k:Fin 2)(hj:j≠0):
    firstPairFlip r (finProdFinEquiv (j,k))=finProdFinEquiv (j,k):=by
  unfold firstPairFlip
  apply Equiv.swap_apply_of_ne_of_ne
  all_goals
    intro he
    exact hj (congrArg Prod.fst ((finProdFinEquiv : Fin (r+1)×Fin 2≃Fin ((r+1)*2)).injective he))

theorem firstPairSource_flip (r:ℕ)(A:OMat ((r+1)*2))(f g:Fin ((r+1)*2)→ℂ)(π:Equiv.Perm (Fin ((r+1)*2))):
    firstPairSourceTerm r A f g (π*firstPairFlip r)= -firstPairSourceTerm r A g f π:=by
  classical
  unfold firstPairSourceTerm
  rw [map_mul,firstPairFlip_sign]
  simp only [Equiv.Perm.mul_apply]
  have h0:firstPairFlip r (finProdFinEquiv ((0:Fin (r+1)),(0:Fin 2)))=finProdFinEquiv ((0:Fin (r+1)),(1:Fin 2)):=Equiv.swap_apply_left _ _
  have h1:firstPairFlip r (finProdFinEquiv ((0:Fin (r+1)),(1:Fin 2)))=finProdFinEquiv ((0:Fin (r+1)),(0:Fin 2)):=Equiv.swap_apply_right _ _
  rw [h0,h1]
  have he:(∏j∈Finset.univ.erase (0:Fin (r+1)),pairAt (r+1) A (π*firstPairFlip r) j)=
      ∏j∈Finset.univ.erase (0:Fin (r+1)),pairAt (r+1) A π j:=by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [pairAt,Equiv.Perm.mul_apply,firstPairFlip_fixes_other r j _ (Finset.ne_of_mem_erase hj)]
  rw [he]
  push_cast
  simp only [mul_neg,neg_mul,mul_one]
  congr 1
  ac_rfl

theorem actual_firstPair_swapped_sum (r:ℕ)(A:OMat ((r+1)*2))(f g:Fin ((r+1)*2)→ℂ):
    (∑π:Equiv.Perm (Fin ((r+1)*2)),firstPairSourceTerm r A g f π)=
      -(∑π:Equiv.Perm (Fin ((r+1)*2)),firstPairSourceTerm r A f g π):=by
  calc
    _=∑π:Equiv.Perm (Fin ((r+1)*2)),firstPairSourceTerm r A g f (π*firstPairFlip r):=(Equiv.sum_comp (Equiv.mulRight (firstPairFlip r)) (firstPairSourceTerm r A g f)).symm
    _=_:=by simp only [firstPairSource_flip,Finset.sum_neg_distrib]

theorem actual_firstPair_rankTwo_sum (r:ℕ)(A:OMat ((r+1)*2))(f g:Fin ((r+1)*2)→ℂ):
    (∑π:Equiv.Perm (Fin ((r+1)*2)),pairDerivativeTerm (r+1) A (rankTwoSource f g) π 0)=
      2*(∑π:Equiv.Perm (Fin ((r+1)*2)),firstPairSourceTerm r A f g π):=by
  have he (π:Equiv.Perm (Fin ((r+1)*2))):pairDerivativeTerm (r+1) A (rankTwoSource f g) π 0=
      firstPairSourceTerm r A f g π-firstPairSourceTerm r A g f π:=by
    unfold pairDerivativeTerm rankTwoSource firstPairSourceTerm
    simp only [pairAt,Matrix.sub_apply,Matrix.vecMulVec_apply]
    rw [mul_sub,sub_mul]
    congr 1 <;> ac_rfl
  simp_rw [he]
  rw [Finset.sum_sub_distrib,actual_firstPair_swapped_sum r A f g]
  rw [sub_neg_eq_add,two_mul]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_firstPair_rankTwo_sum
