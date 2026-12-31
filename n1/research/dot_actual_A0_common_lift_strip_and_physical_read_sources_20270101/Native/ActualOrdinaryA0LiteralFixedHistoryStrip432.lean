import ActualOrdinaryA0FixedCellAnalyticSeam432

/-! Existence of a genuine fixed-history complex strip on the literal
bare and distinct hard-two physical A0 cell aliases; no assumed
analytic cell source and no independent hSeam witness. The width
can depend on the entire fixed history, step and physical lift. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.Elementwise

def ActualA0FixedHistoryStrip432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector):Prop:=
    ∃w:ℝ,0<w∧w<Real.pi∧
      (∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p)∧
      (∀p axis,p∈actualHistoryComplexBox432 w→
        actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
        actualA0ComplexCellSymbol432 S step r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
          actualA0ComplexCellSymbol432 S step r p)

theorem actualFlagshipBareA0FixedHistoryStrip432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (r:LiftVector):ActualA0FixedHistoryStrip432 (actualOrdinaryBareDiagonalHistory432 steps) step r:=
  actualA0FixedCellAnalyticSeam432 _ step r
    (actualFlagshipBareA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ' r)

theorem actualHardTwoA0FixedHistoryStrip432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (r:LiftVector):ActualA0FixedHistoryStrip432 (actualDiagonalHistory steps) step r:=
  actualA0FixedCellAnalyticSeam432 _ step r
   (actualHardTwoA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ' r)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFlagshipBareA0FixedHistoryStrip432
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoA0FixedHistoryStrip432
