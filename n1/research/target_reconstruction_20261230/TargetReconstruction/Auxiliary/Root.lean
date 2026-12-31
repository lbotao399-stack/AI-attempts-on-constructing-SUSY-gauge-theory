import TargetReconstruction.Auxiliary.Positive
import TargetReconstruction.Remaining

/-! # The list of what is left, without the exact part of Step 5

**Conditional**: no clause of `RemainingInputs` is proved here, and the comparison of the two integrals (`comparison`) is one of them. -/

namespace TargetReconstruction

/-- The target from the clauses of `RemainingInputs` alone. -/
theorem superYangMills_of_remaining (h : Nonempty RemainingInputs) : Paper.SuperYangMills :=
  rootFromRemaining Step05.auxiliaryPositive h

end TargetReconstruction
