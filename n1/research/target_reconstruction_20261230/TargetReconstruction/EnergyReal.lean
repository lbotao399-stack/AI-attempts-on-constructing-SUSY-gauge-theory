import TargetReconstruction.EnergyFamily
import TargetReconstruction.Energy.Real.NoMore
import TargetReconstruction.Energy.Real.SelectionReal

/-! `RootFromReal`: the list with real slopes of the bare coupling, in place of its bound on the complex disk. It is the case of `RootFromFamily` in which all schedules agree. -/

namespace TargetReconstruction

/-- **The target from the clauses that remain**, without `coupling`. Conditional: the clauses of `RealInputs`, `rate`, `size` and `floor` among them, are not proved. `AuxiliaryPositive` is proved in `Auxiliary/Positive.lean`. -/
theorem rootFromReal : RootFromReal := fun _ ⟨I⟩ => rootFromFamily ⟨(familyAsksNoMore _ I).choose⟩

/-- **The target from `RealInputs` alone.** The exact part of Step 5 is proved (`Step05.auxiliaryPositive`). Conditional: no clause of `RealInputs` is proved, and the comparison of the two integrals (`comparison`) is one of them. -/
theorem superYangMills_of_real (h : Nonempty (RealInputs fun a => a.Products)) : Paper.SuperYangMills :=
  rootFromReal Step05.auxiliaryPositive h

end TargetReconstruction
