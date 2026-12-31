import GapAverage.Clauses
import TargetReconstruction.PeriodicInputs

/-!
# The mass gap from the correlations at fixed periods

`PeriodicInputs` of the package `target_reconstruction_20261230` gives `AverageInputs` with the same data `o G j d δ z y`. So together with `GapClauses` for these data it gives the target with the mass gap.
Neither of the two structures is proved here.
-/

namespace GapAverage
open TargetReconstruction

/-- `AverageInputs` with the data of `X`. -/
noncomputable def averageOfPeriods (X : PeriodicInputs) : AverageInputs :=
  let Y := X.toCurrent rightAnglesFromPeriods generatorOfRot
  let Z := Y.toRight (rightFromCurrent_of stressFromCurrent Y)
  Z.toAverage (averageFromRight Z)

/-- **The mass gap from the correlations at fixed periods.** -/
def GapFromPeriods : Prop := (∃ X : PeriodicInputs, Nonempty (GapClauses X.o X.G X.j X.d X.δ X.z X.y)) → GapFromTarget.SuperYangMillsWithGap

theorem gapFromPeriods : GapFromPeriods := fun ⟨X, ⟨g⟩⟩ => superYangMillsWithGap_of_clauses (averageOfPeriods X) g

end GapAverage
