import FdWeak
import FdCutClaim

/-!
# Reconstruction on a stable total subspace and locality on a second total subspace
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

def Target : Prop :=
  ∀ {T : Theory} (W Y : Submodule ℂ T.U.smooth), LocalCore.Total T.U W →
    (LocalCore.Stable T.U W ∨ Core T W) → LocalCore.Total T.U Y →
    Bound T → WeakStar T W → WeakMove T W → WeakLorentz T Y → WeakLocal T Y →
    Adjoints T ∧ Translations T ∧ Regular T W ∧ LorentzCorner.Covariant T ∧ Graded T

#print axioms FieldReconstruction.Target
end FieldReconstruction
