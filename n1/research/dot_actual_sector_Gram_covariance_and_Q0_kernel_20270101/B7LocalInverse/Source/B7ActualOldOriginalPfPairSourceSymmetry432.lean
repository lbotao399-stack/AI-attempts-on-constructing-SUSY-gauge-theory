import B7ActualOldOriginalPfPairDerivative432

/-! Exact even block-pair swaps move a marked quadratic source to the
first original ordered pair. No sign or combinatorial factor dropped. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01
open Equiv Equiv.Perm
open scoped Matrix BigOperators

def pairSwapPerm (r:ℕ)(a b:Fin r):Equiv.Perm (Fin (r*2)):=
  (finProdFinEquiv : Fin r×Fin 2≃Fin (r*2)).permCongr (prodCongrLeft (fun _:Fin 2=>Equiv.swap a b))

theorem pairSwapPerm_sign (r:ℕ)(a b:Fin r):sign (pairSwapPerm r a b)=1:=by
  unfold pairSwapPerm
  rw [sign_permCongr,sign_prodCongrLeft,Fin.prod_univ_two,Int.units_mul_self]

theorem pairSwapPerm_apply (r:ℕ)(a b j:Fin r)(k:Fin 2):
    pairSwapPerm r a b (finProdFinEquiv (j,k))=finProdFinEquiv ((Equiv.swap a b) j,k):=by
  simp [pairSwapPerm]

theorem pairAt_comp_pairSwap (r:ℕ)(A:OMat (r*2))(π:Equiv.Perm (Fin (r*2)))(a b j:Fin r):
    pairAt r A (π*pairSwapPerm r a b) j=pairAt r A π ((Equiv.swap a b) j):=by
  simp only [pairAt,Equiv.Perm.mul_apply,pairSwapPerm_apply]

theorem pairDerivativeTerm_swapToFirst (r:ℕ)(A B:OMat ((r+1)*2))
    (π:Equiv.Perm (Fin ((r+1)*2)))(q:Fin (r+1)):
    pairDerivativeTerm (r+1) A B (π*pairSwapPerm (r+1) 0 q) 0=
      pairDerivativeTerm (r+1) A B π q:=by
  classical
  unfold pairDerivativeTerm
  rw [map_mul,pairSwapPerm_sign,mul_one,pairAt_comp_pairSwap,Equiv.swap_apply_left]
  simp_rw [pairAt_comp_pairSwap]
  congr 1
  apply Finset.prod_equiv (Equiv.swap (0:Fin (r+1)) q)
  · intro k
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro hk hq
      apply hk
      exact (Equiv.swap (0:Fin (r+1)) q).injective (hq.trans (Equiv.swap_apply_left 0 q).symm)
    · intro hk h0
      apply hk;rw [h0,Equiv.swap_apply_left]
  · intro k hk;rfl

theorem markedPair_sum_eq_first (r:ℕ)(A B:OMat ((r+1)*2))(q:Fin (r+1)):
    (∑π:Equiv.Perm (Fin ((r+1)*2)),pairDerivativeTerm (r+1) A B π q)=
      ∑π:Equiv.Perm (Fin ((r+1)*2)),pairDerivativeTerm (r+1) A B π 0:=by
  classical
  calc
    _=∑π:Equiv.Perm (Fin ((r+1)*2)),pairDerivativeTerm (r+1) A B (π*pairSwapPerm (r+1) 0 q) 0:=by
      apply Finset.sum_congr rfl;intro π _;exact (pairDerivativeTerm_swapToFirst r A B π q).symm
    _=_:=Equiv.sum_comp (Equiv.mulRight (pairSwapPerm (r+1) 0 q)) (fun π=>pairDerivativeTerm (r+1) A B π 0)

theorem actual_marked_pair_factor (r:ℕ)(A B:OMat ((r+1)*2)):
    (∑π:Equiv.Perm (Fin ((r+1)*2)),∑ j:Fin (r+1),pairDerivativeTerm (r+1) A B π j)=
      ((r+1:ℕ):ℂ)*(∑π:Equiv.Perm (Fin ((r+1)*2)),pairDerivativeTerm (r+1) A B π 0):=by
  rw [Finset.sum_comm]
  simp_rw [markedPair_sum_eq_first]
  simp
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_marked_pair_factor
