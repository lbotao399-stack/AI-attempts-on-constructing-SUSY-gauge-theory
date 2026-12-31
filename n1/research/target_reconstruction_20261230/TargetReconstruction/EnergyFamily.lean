import TargetReconstruction.Auxiliary.Positive
import TargetReconstruction.Energy.Family.Compose
import TargetReconstruction.Energy.Family.Select
import TargetReconstruction.Energy.Real.Quotient

/-! `RootFromFamily`: the estimates of the partition functions for a sequence of schedules, the theory on the schedule `0`. -/

namespace TargetReconstruction

/-- **The target from `FamilyInputs`.** Conditional: no clause of `FamilyInputs` is proved; `size`, `floor`, `rate`, `twist`, `shift`, `sign`, `weak` and the comparison of the two integrals in `arrays` are open estimates. The exact part of Step 5, `AuxiliaryPositive`, is proved in `Auxiliary/Positive.lean` and used here. -/
theorem rootFromFamily : RootFromFamily := rootFromFamily_of Step05.auxiliaryPositive Energy.quotientSmooth Energy.selectionFamily

/-- The same statement with its hypothesis written out. Conditional, as `rootFromFamily` says. -/
theorem superYangMills_of_family (h : Nonempty (FamilyInputs fun a => a.Products)) : Paper.SuperYangMills := rootFromFamily h

end TargetReconstruction
