import ActualOrdinaryA0CenteredResidueWeightedCover432
import ActualOrdinaryA0PhysicalScalarAbsCore432

/-! Direct literal original real physical Fourier coefficient
of the actual ordinary free cell, not a separately declared
complex continuation coefficient. Exact finite centered-digit
lift from original modular coordinate. Bare and hard2 remain
separate actual histories. Fixed entire history only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix Matrix.Norms.Elementwise
noncomputable section

def actualA0LiteralCenteredPhysicalCoeff432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r:HistAlias step.L)(i j:Fin 4)
    (z:LiftVector):ℝ:=
  actualPhysicalFourierCoefficient
    (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l)
      (actualA0CenteredResidueLift432 step r)) z i j

theorem actualA0LiteralCenteredPhysicalCoeffEq432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(r:HistAlias step.L)(i j:Fin 4)
    (z:LiftVector):
    actualA0LiteralCenteredPhysicalCoeff432 S step r i j z=
      actualA0CenteredResidueScalarCoefficient432 S step r i j z:=by
  unfold actualA0LiteralCenteredPhysicalCoeff432 actualA0CenteredResidueScalarCoefficient432
    actualPhysicalFourierCoefficient actualPhysicalScalarComplexCoeff432
  simp_rw [actualA0PhysicalCellRestrict432]

def actualA0LiteralNativeCenteredPhysicalCoeff432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n)
    (i j:Fin 4)(z:LiftVector):ℝ:=
  actualPhysicalFourierCoefficient
    (actualOrdinaryCellSymbol step.L
      (fun l q=>actualRegularA0Alias S step (fun k=>(q k:ℂ)) l)
      (fun k=>((x k).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ))) z i j

theorem actualA0LiteralNativeCenteredPhysicalCoeffEq432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n)
    (i j:Fin 4)(z:LiftVector):
    actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z=
      actualA0NativeResidueScalarCoefficient432 S step x i j z:=by
  exact actualA0LiteralCenteredPhysicalCoeffEq432 S step (actualA0PhysicalResidueDigit432 step x) i j z

def ActualA0LiteralNativeCenteredWeightedCover432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep):Prop:=
    ∃η C:ℝ,0<η∧0≤C∧∀(n:ℕ)(x:Fin 4→ZMod n)(i j:Fin 4),
      (∀z:LiftVector,|actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|≤
        C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))∧
      Summable (fun z:LiftVector=>Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*
        |actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|)∧
      (∑'z:LiftVector,Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*
        |actualA0LiteralNativeCenteredPhysicalCoeff432 S step x i j z|)≤
        C*actualA0FixedLiftMass432 (η/2)

theorem actualA0LiteralNativeCenteredWeightedCoverFromResidue432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:ActualA0CenteredResidueWeightedCover432 S step):
    ActualA0LiteralNativeCenteredWeightedCover432 S step:=by
  simpa [ActualA0LiteralNativeCenteredWeightedCover432,actualA0LiteralNativeCenteredPhysicalCoeffEq432]
    using actualA0NativeAllPeriodsWeightedCover432 S step h

theorem actualFlagshipBareA0LiteralNativeCenteredWeightedCover432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0LiteralNativeCenteredWeightedCover432 (actualOrdinaryBareDiagonalHistory432 steps) step:=
  actualA0LiteralNativeCenteredWeightedCoverFromResidue432 _ step
    (actualFlagshipBareA0CenteredResidueWeightedCover432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

theorem actualHardTwoA0LiteralNativeCenteredWeightedCover432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκ:∀s∈steps,0<s.κ)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ:0<step.J)(hκ':0<step.κ):
    ActualA0LiteralNativeCenteredWeightedCover432 (actualDiagonalHistory steps) step:=
  actualA0LiteralNativeCenteredWeightedCoverFromResidue432 _ step
    (actualHardTwoA0CenteredResidueWeightedCover432 steps step hL hOdd hκ hL' hOdd' hJ hκ')

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0LiteralCenteredPhysicalCoeffEq432
#print axioms Step17Source.Occupied.Marked.actualA0LiteralNativeCenteredPhysicalCoeffEq432
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareA0LiteralNativeCenteredWeightedCover432
#print axioms Step17Source.Occupied.Marked.actualHardTwoA0LiteralNativeCenteredWeightedCover432
