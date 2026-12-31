import TargetReconstruction.Periodic.Compose
import TargetReconstruction.Periodic.Cell
import TargetReconstruction.Periodic.WordN
import TargetReconstruction.Periodic.Chain
import TargetReconstruction.Periodic.Energy
import TargetReconstruction.Periodic.EnergySplit
import TargetReconstruction.Periodic.Point
import TargetReconstruction.Periodic.PointValue

/-!
# From the periods to infinite volume

`rightAnglesFromPeriods` puts the eight closed statements of `Periodic/Nodes.lean` together. No theorem that assumes `RightAngles`, all rotations or the cone is used.
-/

namespace TargetReconstruction

theorem rightAnglesFromPeriods : RightAnglesFromPeriods :=
  Periodic.compose Periodic.cellNode Periodic.wordNode Periodic.valueNode Periodic.splitNode Periodic.chainNode Periodic.boundedNode Periodic.energyNode Periodic.pointNode

end TargetReconstruction
