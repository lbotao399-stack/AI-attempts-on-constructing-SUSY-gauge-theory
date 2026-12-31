import TargetReconstruction.Statements.PeriodicInputs
import TargetReconstruction.PeriodicLimit
import TargetReconstruction.Generator
import TargetReconstruction.CurrentInputs

/-!
# The target from the supercurrent and the correlations at fixed periods

`rootFromPeriods` puts `rightAnglesFromPeriods`, `generatorOfRot` and `rootFromCurrent` together. `PeriodicInputs` has no proof here, so the theorem is conditional.
-/

namespace TargetReconstruction

theorem rootFromPeriods : RootFromPeriods := rootFromPeriods_of rightAnglesFromPeriods generatorOfRot rootFromCurrent

/-- **Conditional**: `Paper.SuperYangMills` from `PeriodicInputs`. -/
theorem superYangMills_of_periodicInputs (X : PeriodicInputs) : Paper.SuperYangMills := rootFromPeriods ⟨X⟩

end TargetReconstruction
