import ActualOrdinaryA0ComplexCellRealityCore432

/-! Literal bare and hard-two A0 complex cell analytic/reality/seam
source in the actual enlarged real cube. A quantitative strip
requires separate history-size bounds; a fixed compact strip is
obtained by actual local analyticity and seam identity. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.Elementwise

structure ActualA0RealCellSource432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector):Prop where
  analytic:∀p,ActualHistoryRealCube432 p→AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p
  reality:∀p,ActualHistoryRealCube432 p→actualA0ComplexCellSymbol432 S step r (-p)=
    (actualA0ComplexCellSymbol432 S step r p).map star
  seam:∀p axis,ActualHistoryRealCube432 p→
    ActualHistoryRealCube432 (actualHistoryMomentumTranslate432 p (Pi.single axis 1))→
    actualA0ComplexCellSymbol432 S step r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
      actualA0ComplexCellSymbol432 S step r p

theorem actualA0RealCellFromHistory432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hL:1<step.L)(hodd:step.L%2=1)
    (hJ:0<step.J)(hκ:0<step.κ)
    (hNorm:PoleNormalizedAtZero S)(hPole:ActualHistoryRealPoleSafe432 S)
    (hPr:ActualHistoryPrincipalSafeRealCube432 S)
    (hPos:ActualHistoryPositiveSplitRealCube432 S)(hAn:ActualHistoryPoleAnalyticRealCube432 S)
    (hEven:ActualHistoryEvenSplit432 S)(hSeam:ActualHistoryRealUnitSeam432 S)
    (r:LiftVector):ActualA0RealCellSource432 S step r:=by
  constructor
  · intro p hp
    apply actualA0ComplexCellSymbolAnalytic432
    intro l
    exact actualA0RealHistoryAliasAnalytic432 S step hκ hNorm hPole hPr hPos hAn p hp l
  · intro p hp
    exact actualA0ComplexCellReality432 S step hodd hκ hJ hNorm hPole hPr hPos hEven p hp r
  · intro p axis hp hp'
    exact actualA0ComplexCellRealSeam432 S step hL hκ hPole hPr hPos hSeam r p axis hp hp'

theorem actualFlagshipBareA0RealCellSource432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (r:LiftVector):ActualA0RealCellSource432 (actualOrdinaryBareDiagonalHistory432 steps) step r:=by
  have hS:=actualHistoryFoldRealSeam432 steps actualOrdinaryBarePoleSplit432
    actualOrdinaryBareRealPoleSafe432 actualOrdinaryBareRealUnitSeam432 hL
  exact actualA0RealCellFromHistory432 _ step hL' hOdd' hJ hκ'
    (actualOrdinaryBareHistoryNormalized432 steps) hS.1
    (actualHistoryFoldPrincipalSafe432 steps _ actualA0BareBasePrincipalSafe432)
    (actualHistoryFoldPositiveSplit432 steps _ actualOrdinaryBareRealPoleSafe432
      actualA0BareBasePositiveSplit432 hκ)
    (actualHistoryFoldAnalyticRealCube432 steps _ actualOrdinaryBareRealPoleSafe432
      actualA0BareBaseAnalyticRealCube432)
    (actualHistoryEvenSplitFold432 _ steps actualOrdinaryBareEvenSplit432 hOdd)
    hS.2 r

theorem actualHardTwoA0RealCellSource432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (r:LiftVector):ActualA0RealCellSource432 (actualDiagonalHistory steps) step r:=by
  have hS:=actualDiagonalHistoryRealSeam432 steps hL
  exact actualA0RealCellFromHistory432 _ step hL' hOdd' hJ hκ'
    (actualDiagonalHistoryNormalized steps) hS.1
    (actualDiagonalHistoryPrincipalSafe432 steps)
    (actualDiagonalHistoryPositiveSplit432 steps hκ)
    (actualDiagonalHistoryAnalyticRealCube432 steps)
    (actualHistoryEvenSplitFold432 _ steps actualHardTwoEvenSplit432 hOdd)
    hS.2 r

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFlagshipBareA0RealCellSource432
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoA0RealCellSource432
