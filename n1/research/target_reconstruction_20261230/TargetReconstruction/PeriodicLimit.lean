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

`quarterFromPeriods` puts the eight closed statements of `Periodic/Nodes.lean` together; `rightAnglesFromPeriods` adds the two clauses on the rotations of the labels. No theorem that assumes `RightAngles`, all rotations or the cone is used.
-/

namespace TargetReconstruction

/-- The right angles from the correlations at fixed periods, without a premise on the rotations of the labels. -/
theorem quarterFromPeriods : QuarterFromPeriods :=
  Periodic.compose Periodic.cellNode Periodic.wordNode Periodic.valueNode Periodic.splitNode Periodic.chainNode Periodic.boundedNode Periodic.energyNode Periodic.pointNode

/-- With the two clauses of `PointLimit` on the labels. -/
theorem rightAnglesFromPeriods : RightAnglesFromPeriods := by
  intro V _ _ o G d S P L
  have Q := quarterFromPeriods V o G d S P ⟨L.limit, L.smooth⟩
  exact { Q with null_rot := L.null_rot, star_rot := L.star_rot }

end TargetReconstruction
