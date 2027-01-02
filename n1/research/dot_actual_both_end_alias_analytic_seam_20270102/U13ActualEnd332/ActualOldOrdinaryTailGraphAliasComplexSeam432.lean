import ActualOldOrdinaryEmptySpinGraph432
import ActualOldOrdinarySpinFilterRoster432
import ActualOldOrdinarySpinGraphAliasSeam432
import ActualHistoryAliasSeam432
/-! True original incoming tail full spin graph respects the
wrapped fine momentum in coarse alias reindex, including empty
width-one history and actual admitted nonempty width>1.
No separately-periodic principal weighted graph claimed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem actualOldOrdinaryAliasWrapCases432(L:ℕ)(axis:Fin 4)(l:HistAlias L):
    actualHistoryAliasWrap432 L axis l=0∨actualHistoryAliasWrap432 L axis l=Pi.single axis 1:=by
  by_cases h:(l axis).val+1=L
  · right
    funext i
    by_cases hi:i=axis <;>simp [actualHistoryAliasWrap432,Pi.single_apply,h,hi]
  · left
    funext i
    simp [actualHistoryAliasWrap432,h]

theorem actualOldOrdinaryTailGraphAliasComplexSeam432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(hA:ActualOldOrdinarySpinAdmitted432 (s::tail))
    (hL:1<s.L)(p:HistMomentum)(axis i:Fin 4)(l:HistAlias s.L):
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)
      (histAliasMomentum s.L (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l)=
    actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)
      (histAliasMomentum s.L p (actualHistoryAliasShift432 s.L s.hL axis l)):=by
  rw [actualHistoryAliasMomentumSeam432 s.L hL p axis l]
  let q:=histAliasMomentum s.L p (actualHistoryAliasShift432 s.L s.hL axis l)
  rcases actualOldOrdinaryAliasWrapCases432 s.L axis l with h|h
  · rw [h]
    have he:actualHistoryMomentumTranslate432 q 0=q:=by funext j;simp [actualHistoryMomentumTranslate432]
    exact congrArg (actualOldOrdinarySpinGraphAlias432 tail (actualOldOrdinaryBandKernelLiteral432 i)) he
  · rw [h]
    cases tail with
    | nil=>rw [actualOldOrdinaryEmptySpinGraph432,actualOldOrdinaryEmptySpinGraph432,actualOldOrdinaryBandKernelPeriod432]
    | cons t rest=>
      have ht:ActualOldOrdinarySpinAdmitted432 (t::rest):=hA.2.2.2.2.2
      have htl:3≤t.L:=by
        cases rest with
        | nil=>exact ht.2.1
        | cons u rest'=>exact ht.2.1
      have hpos:0<actualOldOrdinarySpinWidthLiteral432 rest:=actualOldOrdinarySpinWidthPos432 rest
      have hwidth:1<actualOldOrdinarySpinWidthLiteral432 (t::rest):=by
        change 1<t.L*actualOldOrdinarySpinWidthLiteral432 rest
        nlinarith
      exact actualOldOrdinarySpinGraphAliasSeam432 (t::rest) hwidth q axis i
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasWrapCases432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryTailGraphAliasComplexSeam432
