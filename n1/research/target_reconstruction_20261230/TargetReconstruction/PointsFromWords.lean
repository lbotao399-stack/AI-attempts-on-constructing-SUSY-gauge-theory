import TargetReconstruction.Words.Compose
import TargetReconstruction.Words.Law
import TargetReconstruction.Words.Shell
import TargetReconstruction.Words.Decay
import TargetReconstruction.Words.Rebuild
import TargetReconstruction.Words.Local
import TargetReconstruction.Words.Assemble
import TargetReconstruction.Periodic.EnergySplit

/-!
# Smooth functions at different points from the smeared correlations
-/

namespace TargetReconstruction
open Words

theorem pointsFromWords : PointsFromWords := compose lawNode shellNode decayNode rebuildNode localNode assembleNode Periodic.splitNode

end TargetReconstruction
