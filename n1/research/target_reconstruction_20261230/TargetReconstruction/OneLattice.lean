import TargetReconstruction.OneLattice.Compose
import TargetReconstruction.TargetCutoffs
import TargetReconstruction.Cutoff
import TargetReconstruction.WordInputs

/-!
# The target from correlations on one lattice

The proofs of the statements in `Statements/OneLattice.lean`. `OneLatticeInputs` has no proof here.
-/

namespace TargetReconstruction

/-- **The limits of the lattice correlations on test functions of all points** follow from the limits of smeared words. -/
theorem convergesFromCutoffs : ConvergesFromCutoffs := convergesFromCutoffs_of_boxWords boxWords

/-- **The root on one lattice.** -/
theorem rootFromOneLattice : RootFromOneLattice :=
  rootFromOneLattice_of targetCutoffs firstFromCutoff pointsFromWords convergesFromCutoffs rootFromWords

theorem superYangMills_of_oneLatticeInputs (X : OneLatticeInputs) : Paper.SuperYangMills := rootFromOneLattice ⟨X⟩

end TargetReconstruction
