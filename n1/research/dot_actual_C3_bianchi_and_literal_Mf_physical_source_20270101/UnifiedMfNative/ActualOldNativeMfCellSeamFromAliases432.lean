import ActualOldRegisterPositiveRowsUnified432
import ActualModifiedHistoryMetricLocalSeam432
import ActualOrdinaryA0ComplexCellSeam432

/-! Literal physical J and modified inverse transfer the exact
regular metric seam. No equality of principal pole data asserted. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNativeModifiedInvSeam432(S:ActualDiagonalPoleSplit)(σ:ℝ)(p:HistMomentum)(d:ActualHistoryIntShift432)
    (hH:actualRegularHsymbol S (actualHistoryMomentumTranslate432 p d)=actualRegularHsymbol S p):
    actualModifiedHinv S σ (actualHistoryMomentumTranslate432 p d)=actualModifiedHinv S σ p:=by
  simp [actualModifiedHinv,hH,actualHistDnextPeriod432,actualHistDnextStarPeriod432]

theorem actualOldNativeJSeam432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)(p:HistMomentum)(d:ActualHistoryIntShift432)
    (hH:actualRegularHsymbol S (actualHistoryMomentumTranslate432 p d)=actualRegularHsymbol S p):
    actualJSymbol S σ cd B (actualHistoryMomentumTranslate432 p d)=actualJSymbol S σ cd B p:=by
  ext i j
  cases i with
  | inl i=>rfl
  | inr i=>
    exact congrArg (fun A:Matrix HistTwo HistTwo ℂ=>A i j)
      (actualEllSymbolSeamFromRegular432 S σ cd B p d hH)

theorem actualOldNativeMfCellSeamFromAliases432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(hL:1<step.L)(r:XuGap.ActualNativeCanonicalLiftPath851.LiftVector)
    (p:HistMomentum)(axis:Fin 4)
    (hT:∀l:HistAlias step.L,
      actualRegularTAlias S step (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l=
      actualRegularTAlias S step p (actualHistoryAliasShift432 step.L step.hL axis l))
    (hHi:∀l:HistAlias step.L,let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
      actualRegularHsymbol S (actualHistoryMomentumTranslate432 k (actualHistoryAliasWrap432 step.L axis l))=
      actualRegularHsymbol S k)
    (hHo:actualRegularHsymbol (actualOrdinaryPoleStep S step) (-(actualHistoryMomentumTranslate432 p (Pi.single axis 1)))=
      actualRegularHsymbol (actualOrdinaryPoleStep S step) (-p)):
    actualOrdinaryMfCell S step row r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOrdinaryMfCell S step row r p:=by
  let f:=fun l:HistAlias step.L=>let k:=histAliasMomentum step.L p l
    actualA0ComplexCellPhase432 k r • actualOrdinaryMf S step row p l
  unfold actualOrdinaryMfCell
  calc
    _=∑l:HistAlias step.L,f (actualHistoryAliasShift432 step.L step.hL axis l):=by
      apply Finset.sum_congr rfl
      intro l _
      let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
      let d:=actualHistoryAliasWrap432 step.L axis l
      have hA:=actualHistoryAliasMomentumSeam432 step.L hL p axis l
      have hJ:=actualOldNativeJSeam432 S row.σfine row.cdfine row.fineRoot k d (hHi l)
      have hH:=actualOldNativeModifiedInvSeam432 S row.σfine k d (hHi l)
      have hJout:=actualOldNativeJSeam432 (actualOrdinaryPoleStep S step)
        row.σout row.cdout row.outRoot (-p) (-(Pi.single axis 1)) (by
          rw [←actualHistoryNegTranslate432];exact hHo)
      unfold f actualA0ComplexCellPhase432 actualOrdinaryMf actualComplexSymbolDual
      dsimp only
      rw [hA]
      change actualA0ComplexCellPhase432 (actualHistoryMomentumTranslate432 k d) r • _=
        actualA0ComplexCellPhase432 k r • _
      rw [actualA0ComplexCellPhasePeriod432,hJ,hH,hT l,actualHistoryNegTranslate432,hJout]
    _=∑l:HistAlias step.L,f l:=(actualHistoryAliasShift432 step.L step.hL axis).sum_comp f
    _=_:=rfl

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMfCellSeamFromAliases432
