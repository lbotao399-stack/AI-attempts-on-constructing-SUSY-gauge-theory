import GapAverage.Periods
import TargetReconstruction.WordInputs

/-!
# The mass gap from the smeared correlations at fixed periods

`WordInputs` gives `PeriodicInputs` with the functions `pointsOf W` and the same other data. So together with `GapClauses` for these data it gives the target with the mass gap.
Neither of the two structures is proved here.
-/

namespace GapAverage
open TargetReconstruction

/-- **The mass gap from the smeared correlations at fixed periods.** -/
def GapFromWords : Prop :=
  (∃ X : WordInputs, Nonempty (GapClauses X.o (pointsOf X.W) X.j X.d X.δ X.z X.y)) → GapFromTarget.SuperYangMillsWithGap

theorem gapFromWords : GapFromWords := fun ⟨X, g⟩ => gapFromPeriods ⟨X.toPeriodic pointsFromWords labelsFromPeriods, g⟩

end GapAverage
