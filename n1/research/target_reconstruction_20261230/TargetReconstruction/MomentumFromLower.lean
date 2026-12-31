import TargetReconstruction.MomentumFromLower.Move
import TargetReconstruction.MomentumFromLower.Flux
import TargetReconstruction.MomentumFromLower.Pass
import TargetReconstruction.Words.Law

/-!
# The translation law for all labels from the lowest ones: the proof

The hypotheses `MomentumOn` and `Approximated` are not proved for the fields of the notes. `Approximated` is the hard estimate.
-/

namespace TargetReconstruction

theorem momentumFromLower : MomentumFromLower := Lower.compose Words.lawNode Lower.moveNode Lower.fluxNode Lower.passNode

end TargetReconstruction
