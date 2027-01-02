import ActualOldOrdinaryAliasGraphActualAugmented432
/-! Actual literal original AG compressed reads of any coarse
vector, same retained spin plus and minus. This is not an
occupied/empty surrogate, exact actual matrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open scoped Matrix BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryAliasAGFinePlusRead432(L m:ℕ)(p:HistMomentum)
    (z:Fin 4→ℂ)(l:HistAlias L)(i:Fin 2):
    (actualOldOrdinaryVariableAGAlias432 L m p*ᵥ z)
      (.inl (actualOldOrdinaryActualFinePlusIndex432 L l i))=
      actualOldOrdinaryVariableAliasT432 L m p l*actualOldOrdinarySpinPlusRead432 z i:=by
  let s:=actualOldOrdinaryPlusSpin432 i
  change (∑j:Fin 4,(if s=j then actualOldOrdinaryVariableAliasT432 L m p l else 0)*z j)=_
  rw [Finset.sum_eq_single s]
  · simp [s,actualOldOrdinarySpinPlusRead432]
  · intro j _ hj;simp [Ne.symm hj]
  · simp

theorem actualOldOrdinaryAliasAGCoarseMinusRead432(L m:ℕ)(p:HistMomentum)
    (z:Fin 4→ℂ)(i:Fin 2):
    (actualOldOrdinaryVariableAGAlias432 L m p*ᵥ z)
      (.inr (actualOldOrdinaryActualCoarseMinusIndex432 i))=
      actualOldOrdinarySpinMinusRead432 z i:=by
  let s:=actualOldOrdinaryMinusSpin432 i
  change (∑j:Fin 4,(if s=j then (1:ℂ) else 0)*z j)=_
  rw [Finset.sum_eq_single s]
  · simp [s,actualOldOrdinarySpinMinusRead432]
  · intro j _ hj;simp [Ne.symm hj]
  · simp
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAGFinePlusRead432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryAliasAGCoarseMinusRead432
