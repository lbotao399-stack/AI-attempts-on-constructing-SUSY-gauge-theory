import ActualOrdinaryDualMeromorphicPrincipal432
import ActualOrdinaryA0ComplexCellSeam432
import ActualOldBareRealHistoryCore432

/-! The regular corrected T is meromorphic only on actual safe
punctured real points. Its true alias permutation across a seam
uses the complete meromorphic expression, not a principal branch
period assertion. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

theorem actualOldNativeD1Period432(p:HistMomentum)(d:ActualHistoryIntShift432):
    histD1 (actualHistoryMomentumTranslate432 p d)=histD1 p:=by
  ext i j
  simp [histD1,actualHistQPeriod432]

theorem actualOldNativeD1starPeriod432(p:HistMomentum)(d:ActualHistoryIntShift432):
    histD1star (actualHistoryMomentumTranslate432 p d)=histD1star p:=by
  simp [histD1star,actualHistoryNegTranslate432,actualOldNativeD1Period432]

theorem actualOldNativeF1DiagPeriod432(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(d:ActualHistoryIntShift432):
    histF1Diag step (actualHistoryMomentumTranslate432 p d)=histF1Diag step p:=by
  ext i j
  simp [histF1Diag,Matrix.diagonal_apply,actualHistFilterPeriod432]

theorem actualOldNativeF2DiagPeriod432(step:ActualOrdinaryHistoryStep)(p:HistMomentum)(d:ActualHistoryIntShift432):
    histF2Diag step (actualHistoryMomentumTranslate432 p d)=histF2Diag step p:=by
  ext i j
  simp [histF2Diag,Matrix.diagonal_apply,histF2Entry,histLocalBoxPower,actualHistBoxPeriod432,actualHistLinePeriod432]

theorem actualOldNativeMerRhoPeriod432(S:ActualDiagonalPoleSplit)(p:HistMomentum)(d:ActualHistoryIntShift432)
    (hP:ActualA0PoleSafe432 S p)(hQ:ActualA0PoleSafe432 S (actualHistoryMomentumTranslate432 p d))
    (hG:∀i,S.Gmer (actualHistoryMomentumTranslate432 p d) i=S.Gmer p i):
    actualOrdinaryMerRhoT432 S (actualHistoryMomentumTranslate432 p d)=actualOrdinaryMerRhoT432 S p:=by
  unfold actualOrdinaryMerRhoT432
  rw [←actualA0MerRhoEq432 S _ hQ.hs hQ.hb hQ.ha hQ.hg hQ.hc,
    ←actualA0MerRhoEq432 S _ hP.hs hP.hb hP.ha hP.hg hP.hc]
  simp [actualHistoryMerRho432,actualHistQPeriod432,actualHistQStarPeriod432,hG]

theorem actualOldNativeMerPiPeriod432(S:ActualDiagonalPoleSplit)(p:HistMomentum)(d:ActualHistoryIntShift432)
    (hH:actualRegularHsymbol S (actualHistoryMomentumTranslate432 p d)=actualRegularHsymbol S p)
    (hG:∀i,S.Gmer (actualHistoryMomentumTranslate432 p d) i=S.Gmer p i):
    actualOrdinaryMerPi432 S (actualHistoryMomentumTranslate432 p d)=actualOrdinaryMerPi432 S p:=by
  unfold actualOrdinaryMerPi432 actualHistGmerDiag432
  simp [hH,funext hG,actualOldNativeD1Period432,actualOldNativeD1starPeriod432]

theorem actualOldNativeMerTAliasSeam432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (hL:1<step.L)(p:HistMomentum)(axis:Fin 4)(l:HistAlias step.L)
    (hHi:let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
      actualRegularHsymbol S (actualHistoryMomentumTranslate432 k (actualHistoryAliasWrap432 step.L axis l))=
        actualRegularHsymbol S k)
    (hGi:let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
      ∀i,S.Gmer (actualHistoryMomentumTranslate432 k (actualHistoryAliasWrap432 step.L axis l)) i=S.Gmer k i)
    (hRi:let k:=histAliasMomentum step.L p (actualHistoryAliasShift432 step.L step.hL axis l)
      actualOrdinaryMerRhoT432 S (actualHistoryMomentumTranslate432 k (actualHistoryAliasWrap432 step.L axis l))=
        actualOrdinaryMerRhoT432 S k)
    (hHo:actualRegularHsymbol (actualOrdinaryPoleStep S step) (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualRegularHsymbol (actualOrdinaryPoleStep S step) p)
    (hGo:∀i,(actualOrdinaryPoleStep S step).Gmer (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) i=
      (actualOrdinaryPoleStep S step).Gmer p i)
    (hRo:actualOrdinaryMerRhoT432 (actualOrdinaryPoleStep S step) (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualOrdinaryMerRhoT432 (actualOrdinaryPoleStep S step) p):
    actualOrdinaryMerT432 S step (actualHistoryMomentumTranslate432 p (Pi.single axis 1)) l=
      actualOrdinaryMerT432 S step p (actualHistoryAliasShift432 step.L step.hL axis l):=by
  unfold actualOrdinaryMerT432
  dsimp only at *
  rw [actualHistoryAliasMomentumSeam432 step.L hL p axis l]
  simp [hHi,funext hGi,hRi,hRo,actualOldNativeMerPiPeriod432 _ _ _ hHo hGo,
    actualOldNativeD1Period432,actualOldNativeD1starPeriod432,actualHistoryNegTranslate432,
    actualOldNativeF1DiagPeriod432,actualOldNativeF2DiagPeriod432,actualHistGmerDiag432,
    histLocalBoxPower,actualHistBoxPeriod432]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMerRhoPeriod432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMerTAliasSeam432
