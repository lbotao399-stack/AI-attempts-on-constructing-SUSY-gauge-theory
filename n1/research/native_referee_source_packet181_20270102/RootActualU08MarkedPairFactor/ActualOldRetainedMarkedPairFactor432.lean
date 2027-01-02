import B7ActualOldOriginalPfFirstPairSource432

/-! Keep the first two literal source rows and move only the marked
mass pair among the remaining ordered pairs. The same even block swap
as in the original vacuum insertion preserves the first source order. -/
noncomputable section
set_option maxHeartbeats 500000
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Equiv Equiv.Perm
open scoped Matrix BigOperators

def secondPairSwap432 (r:ℕ)(q:Fin (r+1)):Equiv.Perm (Fin ((r+2)*2)):=
  pairSwapPerm (r+2) ((0:Fin (r+1)).succ) q.succ

theorem secondPairSwap_zero432 (r:ℕ)(q:Fin (r+1))(k:Fin 2):
    secondPairSwap432 r q (finProdFinEquiv ((0:Fin (r+2)),k))=
      finProdFinEquiv ((0:Fin (r+2)),k):=by
  rw [secondPairSwap432,pairSwapPerm_apply,Equiv.swap_apply_of_ne_of_ne]
  all_goals first | exact Fin.succ_ne_zero _ | exact Ne.symm (Fin.succ_ne_zero _)

theorem secondPairSwap_symm_succ432 (r:ℕ)(q j:Fin (r+1)):
    Equiv.swap (0:Fin (r+1)).succ q.succ j.succ = ((Equiv.swap 0 q) j).succ:=by
  by_cases h:j=0
  · subst j; rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
  · by_cases hq:j=q
    · subst j; rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ((Fin.succ_injective _).ne h) ((Fin.succ_injective _).ne hq),
        Equiv.swap_apply_of_ne_of_ne h hq]

def retainedPrefix432 (r:ℕ)(f g:Fin ((r+2)*2)→ℂ)(π:Equiv.Perm (Fin ((r+2)*2))):ℂ:=
  ((sign π:ℤ):ℂ)*f (π (finProdFinEquiv ((0:Fin (r+2)),(0:Fin 2))))*
    g (π (finProdFinEquiv ((0:Fin (r+2)),(1:Fin 2))))

def retainedMarkedTerm432 (r:ℕ)(A B:OMat ((r+2)*2))(f g:Fin ((r+2)*2)→ℂ)
    (π:Equiv.Perm (Fin ((r+2)*2)))(q:Fin (r+1)):ℂ:=
  retainedPrefix432 r f g π *
    pairAt (r+2) B π q.succ *
    ∏j∈Finset.univ.erase q,pairAt (r+2) A π j.succ

theorem retainedPrefix_swap432 (r:ℕ)(q:Fin (r+1))(f g:Fin ((r+2)*2)→ℂ)
    (π:Equiv.Perm (Fin ((r+2)*2))):
    retainedPrefix432 r f g (π*secondPairSwap432 r q)=retainedPrefix432 r f g π:=by
  unfold retainedPrefix432
  rw [map_mul,show sign (secondPairSwap432 r q)=1 from pairSwapPerm_sign _ _ _,mul_one]
  simp only [Equiv.Perm.mul_apply,secondPairSwap_zero432]

theorem retained_pairAt_swap432 (r:ℕ)(A:OMat ((r+2)*2))(π:Equiv.Perm (Fin ((r+2)*2)))
    (q j:Fin (r+1)):
    pairAt (r+2) A (π*secondPairSwap432 r q) j.succ=
      pairAt (r+2) A π ((Equiv.swap 0 q) j).succ:=by
  rw [secondPairSwap432,pairAt_comp_pairSwap,secondPairSwap_symm_succ432]

theorem retainedMarkedTerm_swap432 (r:ℕ)(A B:OMat ((r+2)*2))(f g:Fin ((r+2)*2)→ℂ)
    (π:Equiv.Perm (Fin ((r+2)*2)))(q:Fin (r+1)):
    retainedMarkedTerm432 r A B f g (π*secondPairSwap432 r q) 0=
      retainedMarkedTerm432 r A B f g π q:=by
  classical
  unfold retainedMarkedTerm432
  rw [retainedPrefix_swap432,retained_pairAt_swap432,Equiv.swap_apply_left]
  simp_rw [retained_pairAt_swap432]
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

theorem retainedMarked_sum_eq_first432 (r:ℕ)(A B:OMat ((r+2)*2))(f g:Fin ((r+2)*2)→ℂ)
    (q:Fin (r+1)):
    (∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g π q)=
      ∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g π 0:=by
  classical
  calc
    _=∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g (π*secondPairSwap432 r q) 0:=by
      apply Finset.sum_congr rfl;intro π _;exact (retainedMarkedTerm_swap432 r A B f g π q).symm
    _=_:=Equiv.sum_comp (Equiv.mulRight (secondPairSwap432 r q)) (fun π=>retainedMarkedTerm432 r A B f g π 0)

theorem retainedMarked_factor432 (r:ℕ)(A B:OMat ((r+2)*2))(f g:Fin ((r+2)*2)→ℂ):
    (∑π:Equiv.Perm (Fin ((r+2)*2)),∑ j:Fin (r+1),retainedMarkedTerm432 r A B f g π j)=
      ((r+1:ℕ):ℂ)*(∑π:Equiv.Perm (Fin ((r+2)*2)),retainedMarkedTerm432 r A B f g π 0):=by
  rw [Finset.sum_comm]
  simp_rw [retainedMarked_sum_eq_first432]
  simp

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.retainedMarkedTerm_swap432
#print axioms B7ActualOldOriginalObsGauge.retainedMarked_factor432
