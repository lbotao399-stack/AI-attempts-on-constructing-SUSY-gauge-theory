import ActualOrdinaryA0RealAliasAnalytic432
import ActualHistoryAliasSeam432

/-! Actual A0 meromorphic alias seam: true residue permutation,
one physical wrap, actual complete covariance. Only actual Gmer
is periodic, never individual principal split symbols. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualA0GmerWrap432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(axis:Fin 4)(l:HistAlias step.L)
    (hpun:ActualHistoryRealPuncture432 p)(hSeam:ActualHistoryRealUnitSeam432 S)
    (i:Fin 4):
    let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
    S.Gmer (actualHistoryMomentumTranslate432 k
      (actualHistoryAliasWrap432 step.L axis l)) i=S.Gmer k i:=by
  let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
  have hk:=actualHistoryAliasPhysicalPuncture432 step.L step.hL p hpun
    (actualHistoryAliasShift432 step.L step.hL axis l)
  change _=_
  by_cases hw:(l axis).val+1=step.L
  · have hwrap:actualHistoryAliasWrap432 step.L axis l=Pi.single axis 1:=by
      funext j
      by_cases hj:j=axis <;> simp [actualHistoryAliasWrap432,Pi.single_apply,hj,hw]
    rw [hwrap]
    exact hSeam k hk axis i
  · have hwrap:actualHistoryAliasWrap432 step.L axis l=0:=by
      funext j; simp [actualHistoryAliasWrap432,hw]
    rw [hwrap]
    have hz:actualHistoryMomentumTranslate432 k 0=k:=by
      funext j; simp [actualHistoryMomentumTranslate432]
    rw [hz]

theorem actualA0MeanGmerWrap432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(axis:Fin 4)(l:HistAlias step.L)
    (hpun:ActualHistoryRealPuncture432 p)(hSeam:ActualHistoryRealUnitSeam432 S):
    let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
    histMeanGmer S (actualHistoryMomentumTranslate432 k
      (actualHistoryAliasWrap432 step.L axis l))=histMeanGmer S k:=by
  unfold histMeanGmer
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact actualA0GmerWrap432 S step p axis l hpun hSeam i

theorem actualA0MerWeightDenSeam432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hL:1<step.L)(p:HistMomentum)(axis:Fin 4)
    (hpun:ActualHistoryRealPuncture432 p)(hSeam:ActualHistoryRealUnitSeam432 S):
    actualA0MerWeightDen432 S step (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualA0MerWeightDen432 S step p:=by
  let f:=fun l:HistAlias step.L=>let k:=histAliasMomentum step.L p l
    histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGmer S k
  unfold actualA0MerWeightDen432
  calc
    _=∑l:HistAlias step.L,f (actualHistoryAliasShift432 step.L step.hL axis l):=by
      apply Finset.sum_congr rfl
      intro l _
      dsimp [f]
      rw [actualHistoryAliasMomentumSeam432 step.L hL p axis l]
      unfold histLocalBoxPower
      rw [actualHistBoxPeriod432,actualHistoryNegTranslate432,actualHistBoxPeriod432,
        actualA0MeanGmerWrap432 S step p axis l hpun hSeam]
    _=∑l:HistAlias step.L,f l:=(actualHistoryAliasShift432 step.L step.hL axis).sum_comp f

theorem actualA0MerWeightSeam432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hL:1<step.L)(p:HistMomentum)(axis:Fin 4)
    (l:HistAlias step.L)(hpun:ActualHistoryRealPuncture432 p)
    (hSeam:ActualHistoryRealUnitSeam432 S):
    actualA0MerWeight432 S step (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l=
    actualA0MerWeight432 S step p (actualHistoryAliasShift432 step.L step.hL axis l):=by
  unfold actualA0MerWeight432
  rw [actualA0MerWeightDenSeam432 S step hL p axis hpun hSeam,
    actualHistoryAliasMomentumSeam432 step.L hL p axis l]
  unfold histLocalBoxPower
  dsimp only
  rw [actualHistoryNegTranslate432,actualHistBoxPeriod432,
    actualA0MeanGmerWrap432 S step p axis l hpun hSeam]

theorem actualA0MerSplitSeam432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hL:1<step.L)(p:HistMomentum)(axis:Fin 4)
    (l:HistAlias step.L)(hpun:ActualHistoryRealPuncture432 p)
    (hPole:ActualHistoryRealPoleSafe432 S)(hSeam:ActualHistoryRealUnitSeam432 S):
    actualA0MerSplit432 S step (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l=
    actualA0MerSplit432 S step p (actualHistoryAliasShift432 step.L step.hL axis l):=by
  let O:=actualOrdinaryPoleStep S step
  have hO:=actualOrdinaryHistoryRealUnitSeam432 S step hL hPole hSeam
  have hG:∀i,O.Gmer (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i=O.Gmer p i:=
    fun i=>hO p hpun axis i
  have hR:actualHistoryMerRho432 O (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualHistoryMerRho432 O p:=by
    simp only [actualHistoryMerRho432,hG,actualHistQPeriod432,actualHistQStarPeriod432]
  ext i j
  unfold actualA0MerSplit432 actualHistRankOneK432 actualA0MerLambda432
  change _=_
  rw [actualA0MerWeightSeam432 S step hL p axis l hpun hSeam,
    actualHistoryAliasMomentumSeam432 step.L hL p axis l,
    actualHistFilterStarPeriod432,actualHistQPeriod432,
    actualA0GmerWrap432 S step p axis l hpun hSeam i]
  dsimp only [O] at hG hR
  simp only [hG,hR,actualHistQPeriod432,actualHistQStarPeriod432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0MerSplitSeam432
