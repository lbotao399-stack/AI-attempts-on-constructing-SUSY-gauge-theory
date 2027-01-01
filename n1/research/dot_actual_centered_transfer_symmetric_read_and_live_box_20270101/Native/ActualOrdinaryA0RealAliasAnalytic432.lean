import ActualOrdinaryA0RegularAliasAnalytic432

/-! Actual real-cube holomorphy of literal ordinary A0 for both
actual prior histories. No exclusion of harmonic momentum. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators Matrix.Norms.Elementwise

theorem actualA0RealHistoryAliasAnalytic432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hκ:0<step.κ)
    (hNorm:PoleNormalizedAtZero S)(hPole:ActualHistoryRealPoleSafe432 S)
    (hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)
    (hAn:ActualHistoryPoleAnalyticRealCube432 S)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(l:HistAlias step.L):
    AnalyticAt ℂ (fun q=>actualRegularA0Alias S step q l) p:=by
  let O:=actualOrdinaryPoleStep S step
  have hPo:=actualOrdinaryHistoryRealPoleSafe432 S step hPole
  have hOPr:=actualOrdinaryHistoryPrincipalSafe432 S step hPr
  have hOPos:=actualOrdinaryHistoryPositiveSplit432 S step hκ hPole hPos
  have hOAn:=actualOrdinaryHistoryAnalyticRealCube432 S step hPole hAn
  have hPrp:=hOPr p hp
  have hPrn:=hOPr (-p) (actualHistoryRealCubeNeg432 p hp)
  have hG:∀i,O.Ghat p i≠0:=fun i=>actualHistPosNonzero432
    (actualHistoryGhatPositive432 O p (hOPos p hp) i)
  have hBox:histLocalBoxPower step (histScale step.L p)≠0:=
    pow_ne_zero _ (actualHistBoxPrincipalNonzero432 step.L step.hL p hp)
  have hH:actualRegularHscalar O p≠0:=by
    by_cases hz:p=0
    · subst p
      have hN:=actualOrdinaryPoleNormalized S step hNorm
      simp [actualRegularHscalar,O,hN.hb,histQ,histQstar]
    · exact (actualA0SafeFromActualRealHistory432 O hPo hOPr hOPos p hp
        (actualHistoryRealCubePunctureOfNonzero432 p hp hz)).hh
  have hV:histVregular S step p≠0:=by
    by_cases hz:p=0
    · subst p
      rw [actualA0VregularAtZero432 S step hNorm]
      norm_num
    · exact actualA0VregularNonzeroOfRealHistory432 S step hPole hPos p hp
        (actualHistoryRealCubePunctureOfNonzero432 p hp hz)
  exact actualRegularA0AliasAnalyticAt432 S step p l
    (hAn _ (actualHistoryRealCubeScale432 step.L step.hL p hp))
    (fun a _=>hAn _ (actualHistoryAliasRealCube432 step.L step.hL p hp a))
    (fun a ha=>hPole _ (actualHistoryNonprincipalRealPuncture432 step.L step.hL p hp a
      (Finset.mem_erase.mp ha).1))
    (hOAn (-p) (actualHistoryRealCubeNeg432 p hp))
    (mul_ne_zero hPrp.1 hPrn.1) hPrp.2.1 hG hH hV hBox

theorem actualA0BareBaseAnalyticRealCube432:
    ActualHistoryPoleAnalyticRealCube432 actualOrdinaryBarePoleSplit432:=by
  intro p _
  constructor
  · exact actualHistDeltaAnalyticAt432 p
  · exact analyticAt_const
  · intro i; exact analyticAt_const
  · intro i; exact analyticAt_const

theorem actualFlagshipBareA0RealAliasAnalytic432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(l:HistAlias step.L):
    AnalyticAt ℂ (fun q=>actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps)
      step q l) p:=
  actualA0RealHistoryAliasAnalytic432 _ step hκ'
    (actualOrdinaryBareHistoryNormalized432 steps)
    (actualA0FoldRealPoleSafe432 steps _ actualOrdinaryBareRealPoleSafe432)
    (actualHistoryFoldPrincipalSafe432 steps _ actualA0BareBasePrincipalSafe432)
    (actualHistoryFoldPositiveSplit432 steps _ actualOrdinaryBareRealPoleSafe432
      actualA0BareBasePositiveSplit432 hκ)
    (actualHistoryFoldAnalyticRealCube432 steps _ actualOrdinaryBareRealPoleSafe432
      actualA0BareBaseAnalyticRealCube432) p hp l

theorem actualHardTwoA0RealAliasAnalytic432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hκ:∀s∈steps,0<s.κ)(hκ':0<step.κ)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(l:HistAlias step.L):
    AnalyticAt ℂ (fun q=>actualRegularA0Alias (actualDiagonalHistory steps)
      step q l) p:=
  actualA0RealHistoryAliasAnalytic432 _ step hκ'
    (actualDiagonalHistoryNormalized steps)
    (actualA0FoldRealPoleSafe432 steps _ actualHardHistoryRealPoleSafe432)
    (actualDiagonalHistoryPrincipalSafe432 steps)
    (actualDiagonalHistoryPositiveSplit432 steps hκ)
    (actualDiagonalHistoryAnalyticRealCube432 steps) p hp l

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFlagshipBareA0RealAliasAnalytic432
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoA0RealAliasAnalytic432
