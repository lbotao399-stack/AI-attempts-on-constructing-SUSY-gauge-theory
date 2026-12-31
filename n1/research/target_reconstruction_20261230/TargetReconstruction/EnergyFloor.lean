import TargetReconstruction.EnergyFloor.Compose
import TargetReconstruction.EnergyFloor.Selection

/-! `RootFromFloor`: the list with one magnetic reading for each retained period, in place of the comparison of two boxes and of the bound in the small boxes. -/

namespace TargetReconstruction

/-- **The target from the clauses that remain**, with `floor` in place of `small` and `scalar`. Conditional: the clauses of `FloorInputs`, `floor` among them, are not proved. `AuxiliaryPositive` is proved in `Auxiliary/Positive.lean`. -/
theorem rootFromFloor : RootFromFloor := rootFromFloor_of Energy.Floor.selectionFloor

end TargetReconstruction
