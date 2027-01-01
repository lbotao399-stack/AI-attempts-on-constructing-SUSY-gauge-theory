import TargetReconstruction.Statements.LowerInputs
import TargetReconstruction.MomentumFromLower
import TargetReconstruction.NullFromLower
import TargetReconstruction.AlgebraFromLower
import TargetReconstruction.WordInputs

/-!
# The root from the laws beside finitely many labels

This is conditional: `LowerInputs` is not proved.
-/

namespace TargetReconstruction

theorem rootFromLower : RootFromLower := rootFromLower_of momentumFromLower nullFromLower algebraFromLower rootFromWords

/-- `LowerInputs` implies the target of the paper. -/
theorem superYangMills_of_lowerInputs (h : Nonempty LowerInputs) : Paper.SuperYangMills := rootFromLower h

end TargetReconstruction
