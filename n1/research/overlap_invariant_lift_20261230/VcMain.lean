import VcCompletion
import VcEstimate
import VcAlgebra
import VcCompressedCorner

/-!
# Isometric lift without positivity hypotheses on the intertwiner
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


theorem isometry : IsometryClaim := by
  intro T s z k
  exact isometry_of_bound s k (estimate s k)

#print axioms VacuumCorner.isometry
end VacuumCorner
