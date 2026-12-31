import TargetReconstruction.Energy.Real.Compose
import TargetReconstruction.Energy.Real.NoMore
import TargetReconstruction.Energy.Real.Quotient
import TargetReconstruction.Energy.Real.SelectionReal

/-! `RootFromReal`: the list with real slopes of the bare coupling, in place of its bound on the complex disk. -/

namespace TargetReconstruction

/-- **The target from the clauses that remain**, without `coupling`. Conditional: `AuxiliaryPositive` and the clauses of `RealInputs`, `rate`, `size` and `floor` among them, are not proved. -/
theorem rootFromReal : RootFromReal := rootFromReal_of Energy.quotientSmooth Energy.selectionReal

end TargetReconstruction
