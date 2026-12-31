import GapAverage.Family
import TargetReconstruction.EnergyReal

/-!
# The mass gap beside the list with real slopes of the bare coupling

`GapFromFloor` with `RealInputs` in place of `FloorInputs`. The clauses of the gap (`Gap`) are word for word the same. **No clause is new, and none is proved here.** It is the case of `superYangMillsWithGap_of_family` in which all schedules agree.
-/

noncomputable section
open Complex Filter Matrix MeasureTheory Set
open TargetReconstruction
open scoped Topology ComplexConjugate

namespace GapAverage

/-- **The mass gap from `RealInputs` and the clauses of the gap**, both for the limits that the list allows. Conditional: the clauses of `RealInputs`, `Products` and `Gap` are not proved. `AuxiliaryPositive` is proved in `Auxiliary/Positive.lean`. -/
def GapFromReal : Prop :=
  AuxiliaryPositive → Nonempty (RealInputs fun a => a.Products ∧ Gap a) → GapFromTarget.SuperYangMillsWithGap

/-- **The mass gap from the list with real slopes and the clauses of the gap.** Conditional, as `GapFromReal` says. -/
theorem gapFromReal : GapFromReal := fun _ ⟨I⟩ => superYangMillsWithGap_of_family ⟨(familyAsksNoMore _ I).choose⟩

/-- **The mass gap from the list and the clauses of the gap alone.** The exact part of Step 5 is proved (`Step05.auxiliaryPositive`). Conditional: no clause of `RealInputs`, `Products` or `Gap` is proved. -/
theorem superYangMillsWithGap_of_real (h : Nonempty (RealInputs fun a => a.Products ∧ Gap a)) : GapFromTarget.SuperYangMillsWithGap :=
  gapFromReal Step05.auxiliaryPositive h

end GapAverage
