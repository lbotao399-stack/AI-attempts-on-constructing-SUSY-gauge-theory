import TargetReconstruction.PointsFromWords
import TargetReconstruction.LabelsFromStress
import TargetReconstruction.PeriodicInputs

/-!
# The target from the supercurrent and the smeared correlations at fixed periods

`rootFromWords` puts `pointsFromWords`, `quarterFromPeriods`, `stressFromQuarter`, `labelsFromStress`, `generatorOfRot` and `rootFromPeriods` together. `WordInputs` has no proof here, so the theorem is conditional.
-/

namespace TargetReconstruction

theorem labelsFromPeriods : LabelsFromPeriods := labelsFromPeriods_of quarterFromPeriods stressFromQuarter labelsFromStress generatorOfRot

theorem rootFromWords : RootFromWords := rootFromWords_of pointsFromWords labelsFromPeriods rootFromPeriods

/-- **Conditional**: `Paper.SuperYangMills` from `WordInputs`. -/
theorem superYangMills_of_wordInputs (X : WordInputs) : Paper.SuperYangMills := rootFromWords ⟨X⟩

end TargetReconstruction
