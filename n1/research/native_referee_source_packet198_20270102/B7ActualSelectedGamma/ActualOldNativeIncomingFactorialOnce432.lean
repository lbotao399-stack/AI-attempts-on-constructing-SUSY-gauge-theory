import ActualOldNativeIncomingCopyKey432
import ActualOldOrdinarySupportRecordCore432
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualOrdinaryProjectedComponentWindow851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Key:Type}
variable (L:ℕ)(D:Key→ActualOrdinaryDecoratedRead n m)
variable (mult:ℕ)(copy:Fin mult→Key)
local instance : DecidableEq (actualOrdinaryProjectedComponents D L).ConnectedComponent := Classical.decEq _

theorem actualOldNativeIncomingSharedAnchor432
    (anchor:NativeSite m)(hAnchor:∀i,anchor∈ordinaryOutputCompleteSupport L (D (copy i)))
    (i j:Fin mult):
    (actualOrdinaryProjectedComponents D L).connectedComponentMk (copy i)=
      (actualOrdinaryProjectedComponents D L).connectedComponentMk (copy j):=by
  by_cases h:copy i=copy j
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.eq.mpr
      (show (actualOrdinaryProjectedComponents D L).Adj (copy i) (copy j) from
        ⟨h,fun hd=>(Finset.disjoint_left.mp hd) (hAnchor i) (hAnchor j)⟩).reachable

def actualOldNativeIncomingCountAt432
    (c:(actualOrdinaryProjectedComponents D L).ConnectedComponent):ℕ:=by
  classical
  exact (Finset.univ.filter fun i:Fin mult=>
    (actualOrdinaryProjectedComponents D L).connectedComponentMk (copy i)=c).card

theorem actualOldNativeIncomingCountAllOrZero432
    (anchor:NativeSite m)(hAnchor:∀i,anchor∈ordinaryOutputCompleteSupport L (D (copy i)))
    (hm:0<mult)(c:(actualOrdinaryProjectedComponents D L).ConnectedComponent):
    actualOldNativeIncomingCountAt432 L D mult copy c=
      if (actualOrdinaryProjectedComponents D L).connectedComponentMk (copy ⟨0,hm⟩)=c then mult else 0:=by
  classical
  let C0:=(actualOrdinaryProjectedComponents D L).connectedComponentMk (copy ⟨0,hm⟩)
  have he:∀i:Fin mult,(actualOrdinaryProjectedComponents D L).connectedComponentMk (copy i)=C0:=
    fun i=>actualOldNativeIncomingSharedAnchor432 L D mult copy anchor hAnchor i ⟨0,hm⟩
  unfold actualOldNativeIncomingCountAt432
  by_cases hc:C0=c
  · rw [if_pos hc]
    have hf:(Finset.univ.filter (fun i:Fin mult=>
      (actualOrdinaryProjectedComponents D L).connectedComponentMk (copy i)=c))=Finset.univ:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      exact (he i).trans hc
    rw [hf,Finset.card_univ,Fintype.card_fin]
  · rw [if_neg hc]
    have hf:(Finset.univ.filter (fun i:Fin mult=>
      (actualOrdinaryProjectedComponents D L).connectedComponentMk (copy i)=c))=∅:=by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      exact fun hh=>hc ((he i).symm.trans hh)
    rw [hf,Finset.card_empty]

variable [Fintype (actualOrdinaryProjectedComponents D L).ConnectedComponent]
theorem actualOldNativeIncomingFactorialOnce432
    (anchor:NativeSite m)(hAnchor:∀i,anchor∈ordinaryOutputCompleteSupport L (D (copy i))):
    (∏c:(actualOrdinaryProjectedComponents D L).ConnectedComponent,
      (actualOldNativeIncomingCountAt432 L D mult copy c).factorial)=mult.factorial:=by
  classical
  by_cases hm:0<mult
  · let c0:=(actualOrdinaryProjectedComponents D L).connectedComponentMk (copy ⟨0,hm⟩)
    calc
      _=(actualOldNativeIncomingCountAt432 L D mult copy c0).factorial:=by
        apply Finset.prod_eq_single c0
        · intro c _ hne
          rw [actualOldNativeIncomingCountAllOrZero432 L D mult copy anchor hAnchor hm c,if_neg hne.symm]
          rfl
        · intro h; exact False.elim (h (Finset.mem_univ _))
      _=_:=by rw [actualOldNativeIncomingCountAllOrZero432 L D mult copy anchor hAnchor hm c0,if_pos rfl]
  · have hm0:mult=0:=Nat.eq_zero_of_not_pos hm
    have hzero:∀c:(actualOrdinaryProjectedComponents D L).ConnectedComponent,
        actualOldNativeIncomingCountAt432 L D mult copy c=0:=by
      intro c
      unfold actualOldNativeIncomingCountAt432
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i _
      exact hm (Nat.zero_lt_of_lt i.isLt)
    simp [hzero,hm0]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeIncomingSharedAnchor432
#print axioms Step17Source.Occupied.Marked.actualOldNativeIncomingCountAllOrZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeIncomingFactorialOnce432
