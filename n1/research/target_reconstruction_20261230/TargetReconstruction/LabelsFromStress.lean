import TargetReconstruction.LabelTurns.Compose
import TargetReconstruction.LabelTurns.Reflect
import TargetReconstruction.LabelTurns.SpinStar
import TargetReconstruction.LabelTurns.Plane
import TargetReconstruction.LabelTurns.Group
import TargetReconstruction.LabelTurns.Dense
import TargetReconstruction.CurrentInputs

/-!
# All rotations of the labels from the stress tensor

`null_rot` and `star_rot` follow from the clauses with right angles and five laws of the stress tensor. So they come before the cone, and `StressFromCurrent` gives the other laws of the tensor as it is.
-/

namespace TargetReconstruction
open LabelTurns

theorem labelsFromTurns : LabelsFromTurns := compose reflectNode spinStarNode planeNode groupNode denseNode

theorem labelsFromStress : LabelsFromStress := labelsFromStress_of labelsFromTurns

theorem stressFromQuarter : StressFromQuarter := stressFromQuarter_of labelsFromTurns stressFromCurrent

end TargetReconstruction
