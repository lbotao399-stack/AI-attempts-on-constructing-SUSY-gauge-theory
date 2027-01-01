import ActualOrdinaryA0LiteralFixedHistoryStrip432

/-! One positive complex width for ALL physical lifted displacements
at the same actual fixed history and step. The finite alias family,
not the infinite family of phases, determines the strip. Phases are
entire. This is uniform in lift; no quantitative history-uniform
width or all-stage coefficient estimate is claimed. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.Elementwise

def ActualA0CommonLiftStrip432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep):Prop:=
    ∃w:ℝ,0<w∧w<Real.pi∧∀r:LiftVector,
      (∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p)∧
      (∀p axis,p∈actualHistoryComplexBox432 w→
        actualHistoryMomentumTranslate432 p (Pi.single axis 1)∈actualHistoryComplexBox432 w→
        actualA0ComplexCellSymbol432 S step r (actualHistoryMomentumTranslate432 p (Pi.single axis 1))=
          actualA0ComplexCellSymbol432 S step r p)

theorem actualA0CommonLiftStripFromAlias432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)
    (hA:∀p,ActualHistoryRealCube432 p→∀l:HistAlias step.L,
      AnalyticAt ℂ (fun q=>actualRegularA0Alias S step q l) p)
    (hR:∀r:LiftVector,ActualA0RealCellSource432 S step r):
    ActualA0CommonLiftStrip432 S step:=by
  let U:=(⋂l:HistAlias step.L,{p:HistMomentum|AnalyticAt ℂ (fun q=>actualRegularA0Alias S step q l) p})
  have hU:IsOpen U:=isOpen_iInter_of_finite (fun l=>isOpen_analyticAt ℂ (fun q=>actualRegularA0Alias S step q l))
  have hreal:actualHistoryRealCompact432 (3*Real.pi/2)⊆U:=by
    intro p hp
    apply Set.mem_iInter.mpr
    intro l
    exact hA p (actualHistoryRealCompactInsideCube432 p hp) l
  obtain ⟨w,hw,hB⟩:=actualHistoryComplexBoxFromRealOpen432 U hU hreal
  let v:=min w (Real.pi/4)
  have hv:0<v:=lt_min hw (by positivity)
  have hvp:v<Real.pi:=(min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
  have hAlias:∀p∈actualHistoryComplexBox432 v,∀l:HistAlias step.L,
      AnalyticAt ℂ (fun q=>actualRegularA0Alias S step q l) p:=by
    intro p hp l
    have hu:p∈U:=hB (fun i=>⟨(hp i).1.trans_le (by linarith [min_le_left w (Real.pi/4)]),
      (hp i).2.trans_le (min_le_left _ _)⟩)
    exact Set.mem_iInter.mp hu l
  refine ⟨v,hv,hvp,fun r=>?_⟩
  have hc:∀p∈actualHistoryComplexBox432 v,AnalyticAt ℂ (actualA0ComplexCellSymbol432 S step r) p:=
    fun p hp=>actualA0ComplexCellSymbolAnalytic432 S step r p (hAlias p hp)
  exact ⟨hc,actualA0ComplexCellLocalSeam432 S step r (hR r) v hv hvp hc⟩

theorem actualFlagshipBareA0CommonLiftStrip432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0CommonLiftStrip432 (actualOrdinaryBareDiagonalHistory432 steps) step:=
  actualA0CommonLiftStripFromAlias432 _ step
    (fun p hp l=>actualFlagshipBareA0RealAliasAnalytic432 steps step hκ hκ' p hp l)
    (actualFlagshipBareA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

theorem actualHardTwoA0CommonLiftStrip432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0CommonLiftStrip432 (actualDiagonalHistory steps) step:=
  actualA0CommonLiftStripFromAlias432 _ step
    (fun p hp l=>actualHardTwoA0RealAliasAnalytic432 steps step hκ hκ' p hp l)
    (actualHardTwoA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFlagshipBareA0CommonLiftStrip432
#print axioms Step17Source.Occupied.HardTwo.actualHardTwoA0CommonLiftStrip432
