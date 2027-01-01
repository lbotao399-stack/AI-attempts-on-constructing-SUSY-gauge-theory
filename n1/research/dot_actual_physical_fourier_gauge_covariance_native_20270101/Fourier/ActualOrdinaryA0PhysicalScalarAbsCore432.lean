import ActualPhysicalScalarCoverAbs432
import ActualOrdinaryA0FixedCellAnalyticSeam432
import ActualOrdinaryA0PhysicalCellRestriction432

/-! Actual A0 full physical Fourier inversion and exact absolute
cover coefficients, for each literal physical cell r. Separate
flagship bare and compound donor terminals. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix Matrix.Norms.Elementwise

def actualA0PhysicalScalar432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (r:LiftVector)(i j:Fin 4)(p:Momentum):ℂ:=
  actualA0ComplexCellSymbol432 S step r (fun k=>(p k:ℂ)) i j

theorem actualA0PhysicalBoxReal432 (p:Momentum)(hp:p∈physicalMomentumBox):
    ActualHistoryRealCube432 (fun i=>(p i:ℂ)):=by
  intro i
  exact ⟨by simp,by simpa using (abs_le.mpr (hp i)).trans_lt (by linarith [Real.pi_pos])⟩

theorem actualA0PhysicalScalarCoeffAbs432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(h:ActualA0RealCellSource432 S step r)
    (i j:Fin 4):
    Summable (fun z:LiftVector=>|(actualPhysicalScalarComplexCoeff432
      (actualA0PhysicalScalar432 S step r i j) z).re|):=by
  obtain ⟨w,hw,_,hA,hSeam⟩:=actualA0FixedCellAnalyticSeam432 S step r h
  let f:=fun p:HistMomentum=>actualA0ComplexCellSymbol432 S step r p i j
  have hf:∀p∈actualHistoryComplexBox432 w,AnalyticAt ℂ f p:=by
    intro p hp
    exact (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hA p hp) i)) j
  have hs:ActualPhysicalScalarLocalSeam432 f w:=by
    intro p axis hp hq
    exact congrFun (congrFun (hSeam p axis hp hq) i) j
  exact actualPhysicalScalarCoverAbsFromAnalyticBox432 f w hw hf hs


/-- Literal actual physical coefficient from the same full ordinary
cell symbol. The bridge uses the verified real restriction, not a
new identified continuum operator. -/
theorem actualA0LiteralPhysicalCoeffAbs432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(h:ActualA0RealCellSource432 S step r)
    (i j:Fin 4):
    Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
      (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l) r) z i j|):=by
  have hEq:(fun z:LiftVector=>|actualPhysicalFourierCoefficient
      (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l) r) z i j|)=
    (fun z:LiftVector=>|(actualPhysicalScalarComplexCoeff432 (actualA0PhysicalScalar432 S step r i j) z).re|):=by
    funext z
    unfold actualPhysicalFourierCoefficient actualPhysicalScalarComplexCoeff432
    simp_rw [actualA0PhysicalScalar432,actualA0PhysicalCellRestrict432]
  rw [hEq]
  exact actualA0PhysicalScalarCoeffAbs432 S step r h i j

theorem actualFlagshipBareA0LiteralPhysicalCoeffAbs432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (r:LiftVector)(i j:Fin 4):
    Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
      (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step (fun k=>(q k:ℂ)) l) r) z i j|):=
  actualA0LiteralPhysicalCoeffAbs432 _ step r
    (actualFlagshipBareA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ' r) i j

theorem actualHardTwoA0LiteralPhysicalCoeffAbs432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ)
    (r:LiftVector)(i j:Fin 4):
    Summable (fun z:LiftVector=>|actualPhysicalFourierCoefficient
      (actualOrdinaryCellSymbol step.L (fun l q=>actualRegularA0Alias (actualDiagonalHistory steps) step (fun k=>(q k:ℂ)) l) r) z i j|):=
  actualA0LiteralPhysicalCoeffAbs432 _ step r
    (actualHardTwoA0RealCellSource432 steps step hL hOdd hκ hL' hOdd' hJ hκ' r) i j

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0LiteralPhysicalCoeffAbs432
#print axioms Step17Source.Occupied.Marked.actualHardTwoA0LiteralPhysicalCoeffAbs432
