import TargetReconstruction.Remaining.Positive
import TargetReconstruction.BareLabels
import TargetReconstruction.EnergyOnLattice

/-!
# The target from the one list of what is left

`rootFromRemaining` is **conditional**: `RemainingInputs` has no proof. `AuxiliaryPositive` is proved in `Auxiliary/Positive.lean`, and `Auxiliary/Root.lean` puts it in. The table of the clauses is in `Statements/Remaining.lean`. The closed step that is new is `reflectionFromComparison`.
-/

namespace TargetReconstruction

theorem rootFromRemaining : RootFromRemaining :=
  rootFromRemaining_of bareArray rotationFromReference referenceFromNull reflectionFromComparison rootFromEnergyBounds

/-- **The target from what is left.** Conditional: the clauses of `RemainingInputs` are not proved. -/
theorem superYangMills_of_remainingInputs (h : AuxiliaryPositive) (I : RemainingInputs) : Paper.SuperYangMills := rootFromRemaining h ⟨I⟩

end TargetReconstruction
