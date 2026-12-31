import TargetReconstruction.Statements.OpenInputs
import TargetReconstruction.LimitsFromBounds
import TargetReconstruction.TargetCutoffs
import TargetReconstruction.LowerInputs

/-! # The target from `OpenInputs`

Conditional: `OpenInputs` is the list of what is not proved. -/

namespace TargetReconstruction

theorem rootFromOpen : RootFromOpen :=
  rootFromOpen_of targetCutoffs firstFromCutoff fieldsFromRaw momentumFromLower nullFromLower algebraFromLower rootFromBounds

theorem superYangMills_of_openInputs (h : Nonempty OpenInputs) : Paper.SuperYangMills := rootFromOpen h

end TargetReconstruction
