import TargetReconstruction.Statements.CurrentInputs
import TargetReconstruction.Current.Compose
import TargetReconstruction.Current.StarFlows
import TargetReconstruction.Current.Twice
import TargetReconstruction.Current.Tensor
import TargetReconstruction.Current.Labels
import TargetReconstruction.Current.Curl
import TargetReconstruction.RightInputs

/-!
# The target theorem from the supercurrent, without a separate stress tensor

`stressFromCurrent` proves the clauses `momentum`, `conserved`, `tensor` and `star` of `StressLaws` for the symmetric part of the variation of the supercurrent. `spin`, `mean` and `generator` stay hypotheses,
and `CurrentLaws.antisymmetric` stands in place of `StressLaws.symmetric`. `CurrentInputs` itself has no proof here.
-/

namespace TargetReconstruction

theorem stressFromCurrent : StressFromCurrent :=
  Current.stressFromCurrent_of Current.starFlowsNode Current.twiceNode Current.tensorNode Current.commuteNode Current.curlNode Current.adjointNode

theorem rootFromCurrent : RootFromCurrent := rootFromCurrent_of stressFromCurrent rootFromRight

theorem superYangMills_of_currentInputs (X : CurrentInputs) : Paper.SuperYangMills := rootFromCurrent ⟨X⟩

end TargetReconstruction
