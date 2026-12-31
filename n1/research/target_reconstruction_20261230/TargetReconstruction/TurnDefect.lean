import TargetReconstruction.Turn.Compose
import TargetReconstruction.Turn.TargetDefect
import TargetReconstruction.Turn.Expectation
import TargetReconstruction.Turn.Sites
import TargetReconstruction.Turn.PointsTurn
import TargetReconstruction.Turn.Label
import TargetReconstruction.Turn.FieldTurn
import TargetReconstruction.Turn.Generate
import TargetReconstruction.Turn.SeparateTurn
import TargetReconstruction.Turn.TameTurn
import TargetReconstruction.Turn.Telescope

/-!
# Right angles on the lattice of `Paper.Target`

The four statements of `Statements/TurnDefect.lean`. `turnExpectation` is proved in `Turn/Expectation.lean`.
-/

namespace TargetReconstruction

/-- The defect of a smeared field is a sum of defects at the sites. -/
theorem defectAtSites : DefectAtSites := defectAtSites_of quarterPoints

/-- The defect of a target field is a commutator of `Z` and the difference of two plaquettes. -/
theorem targetDefect : TargetDefect := targetDefect_of quarterLabelTurn fieldTurn

/-- If the words with one defect tend to zero, the limits are invariant under right angles. -/
theorem rotationFromDefect : RotationFromDefect :=
  rotationFromDefect_of quarterPoints quarterGenerate (quarterSeparate_of quarterPoints) (quarterStep_of turnExpectation quarterTame (quarterSeparate_of quarterPoints))

end TargetReconstruction
