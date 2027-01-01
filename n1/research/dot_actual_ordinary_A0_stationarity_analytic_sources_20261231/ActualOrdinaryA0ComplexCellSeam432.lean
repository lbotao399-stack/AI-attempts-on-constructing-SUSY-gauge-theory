import ActualOrdinaryA0MeromorphicAliasSeam432
import ActualFlagshipBarePhysicalStationaryRows432

/-! Literal complex cell extension of the actual physical A0
Fourier symbol. Only the sum is periodic on the local box overlap. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators

def actualA0ComplexCellPhase432 (p:HistMomentum)(r:LiftVector):ℂ:=
  Complex.exp (Complex.I*(∑i:Fin 4,p i*(r i:ℂ)))

def actualA0ComplexCellSymbol432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(p:HistMomentum):
    Matrix (Fin 4) (Fin 4) ℂ:=
  ∑l:HistAlias step.L,actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r •
    actualRegularA0Alias S step p l

theorem actualA0ComplexCellPhasePeriod432 (p:HistMomentum)(r:LiftVector)
    (d:ActualHistoryIntShift432):
    actualA0ComplexCellPhase432 (actualHistoryMomentumTranslate432 p d) r=
      actualA0ComplexCellPhase432 p r:=by
  unfold actualA0ComplexCellPhase432
  have hsum:(∑i:Fin 4,actualHistoryMomentumTranslate432 p d i*(r i:ℂ))=
      (∑i:Fin 4,p i*(r i:ℂ))+
        (2*Real.pi:ℂ)*((∑i:Fin 4,d i*r i:ℤ):ℂ):=by
    simp only [actualHistoryMomentumTranslate432,add_mul,Finset.sum_add_distrib,
      Int.cast_sum,Int.cast_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum,actualHistoryExpIntegerPeriod432]

theorem actualA0ComplexCellSymbolAnalytic432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(p:HistMomentum)
    (hA:∀l:HistAlias step.L,AnalyticAt ℂ (fun q=>actualRegularA0Alias S step q l) p):
    AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p:=by
  apply analyticAt_pi_iff.mpr
  intro i
  apply analyticAt_pi_iff.mpr
  intro j
  simp only [actualA0ComplexCellSymbol432,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply analyticAt_fun_sum
  intro l _
  apply AnalyticAt.mul
  · unfold actualA0ComplexCellPhase432
    apply (actualHistoryExpAnalyticAt432 _).comp
    apply AnalyticAt.mul analyticAt_const
    apply analyticAt_fun_sum
    intro k _
    exact (((actualHistCoordAnalyticAt432 k _).comp
      (actualHistAliasAnalyticAt432 step.L l p)).mul analyticAt_const)
  · exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hA l) i)) j

theorem actualA0RegularSplitFromReal432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hκ:0<step.κ)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hpun:ActualHistoryRealPuncture432 p)
    (l:HistAlias step.L):
    actualRegularA0Alias S step p l=actualA0MerSplit432 S step p l:=by
  let O:=actualOrdinaryPoleStep S step
  have hs:=hPole _ (actualHistoryScalePuncture432 step.L step.hL p hpun)
  have hOut:=actualA0SafeFromActualRealHistory432 O
    (actualOrdinaryHistoryRealPoleSafe432 S step hPole)
    (actualOrdinaryHistoryPrincipalSafe432 S step hPr)
    (actualOrdinaryHistoryPositiveSplit432 S step hκ hPole hPos) p hp hpun
  rw [actualA0RegularMeromorphic432 S step p l hs hκ.ne'
    (pow_ne_zero _ (actualHistBoxPrincipalNonzero432 step.L step.hL p hp))
    (actualA0VregularNonzeroOfRealHistory432 S step hPole hPos p hp hpun) hOut.hg]
  symm
  exact actualA0MerSplitExpanded432 S step p l hs hOut.hg hOut.hh
    (actualA0LambdaCoarse432 O p hOut.hs hOut.hb hOut.ha hOut.hg hOut.hc)
    (actualA0MerRhoEq432 O p hOut.hs hOut.hb hOut.ha hOut.hg hOut.hc)

theorem actualA0ComplexCellRealSeam432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hL:1<step.L)(hκ:0<step.κ)
    (hPole:ActualHistoryRealPoleSafe432 S)(hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)(hSeam:ActualHistoryRealUnitSeam432 S)
    (r:LiftVector)(p:HistMomentum)(axis:Fin 4)
    (hp:ActualHistoryRealCube432 p)
    (hp':ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 p (Pi.single axis 1))):
    actualA0ComplexCellSymbol432 S step r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualA0ComplexCellSymbol432 S step r p:=by
  let p':=actualHistoryMomentumTranslate432 p (Pi.single axis 1)
  have hp0:p≠0:=by
    intro h0
    have hh:=(hp' axis).2
    simp [h0,actualHistoryMomentumTranslate432,Pi.single_apply,
      abs_of_pos (by positivity:0<2*Real.pi)] at hh
  have hpun:=actualHistoryRealCubePunctureOfNonzero432 p hp hp0
  have hpun':=actualHistoryTranslatePuncture432 p (Pi.single axis 1) hpun
  let f:=fun l:HistAlias step.L=>actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r •
    actualRegularA0Alias S step p l
  unfold actualA0ComplexCellSymbol432
  calc
    _=∑l:HistAlias step.L,f (actualHistoryAliasShift432 step.L step.hL axis l):=by
      apply Finset.sum_congr rfl
      intro l _
      dsimp [f]
      rw [actualA0RegularSplitFromReal432 S step hκ hPole hPr hPos _ hp' hpun' l,
        actualA0MerSplitSeam432 S step hL p axis l hpun hPole hSeam,
        ←actualA0RegularSplitFromReal432 S step hκ hPole hPr hPos p hp hpun,
        actualHistoryAliasMomentumSeam432 step.L hL p axis l,
        actualA0ComplexCellPhasePeriod432]
    _=∑l:HistAlias step.L,f l:=(actualHistoryAliasShift432 step.L step.hL axis).sum_comp f

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0ComplexCellRealSeam432
