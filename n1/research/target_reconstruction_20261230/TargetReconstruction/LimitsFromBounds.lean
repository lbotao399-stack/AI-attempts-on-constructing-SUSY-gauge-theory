import TargetReconstruction.Bounds.Compose
import TargetReconstruction.Bounds.Diagonal
import TargetReconstruction.Bounds.Support
import TargetReconstruction.Bounds.Array
import TargetReconstruction.Bounds.Enlarge
import TargetReconstruction.Bounds.Laws
import TargetReconstruction.Bounds.Wall
import TargetReconstruction.Periodic.Cell
import TargetReconstruction.Periodic.WordN
import TargetReconstruction.Periodic.EnergySplit
import TargetReconstruction.LabelSection.Compose
import TargetReconstruction.OneLattice
import TargetReconstruction.Statements.LimitsFromBounds

/-! # Convergence of the correlations from bounds

`LimitsFromBounds` is closed. `RootFromBounds` is conditional: `BoundInputs` contains the unproved
estimates and laws. -/

namespace TargetReconstruction

theorem limitsFromBounds : LimitsFromBounds :=
  Bounds.limitsFromBounds_of Bounds.diagonalNode Bounds.supportNode Bounds.arrayNode Bounds.enlargeNode Bounds.lawsNode Bounds.wallNode
    Periodic.splitNode Periodic.cellNode Periodic.wordNode

theorem rootFromBounds : RootFromBounds := rootFromBounds_of limitsFromBounds fieldsFromRaw rootFromOneLattice

end TargetReconstruction
