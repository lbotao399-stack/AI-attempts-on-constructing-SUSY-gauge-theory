import ActualOrdinaryA0ComplexCellRealityCore432
import OriginalActualPhysicalFlatCellCore851

/-! Literal physical restriction of the same exact cell symbol, with
integer alias offset preserved before casting. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
theorem actualA0PhysicalCellRestrict432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(r:LiftVector)(p:Momentum):
    actualA0ComplexCellSymbol432 S step r (fun i=>(p i:ℂ))=
      actualOrdinaryCellSymbol step.L
        (fun l q=>actualRegularA0Alias S step (fun i=>(q i:ℂ)) l) r p:=by
  unfold actualA0ComplexCellSymbol432 actualOrdinaryCellSymbol
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  unfold actualA0ComplexCellPhase432 physicalCellPhase dotLift
  congr 2
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  simp only [histAliasMomentum,physicalAliasMomentum]
  push_cast
  have hc : (((step.L-1:ℕ):ℤ)/(2:ℤ))=(((step.L-1)/2:ℕ):ℤ) :=
    (Int.natCast_ediv (step.L-1) 2).symm
  have hC : ((((step.L-1:ℕ):ℤ)/(2:ℤ):ℤ):ℂ)=(((step.L-1)/2:ℕ):ℂ):=by
    simpa only [Int.cast_natCast] using congrArg (fun z:ℤ=>(z:ℂ)) hc
  rw [hC]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0PhysicalCellRestrict432
