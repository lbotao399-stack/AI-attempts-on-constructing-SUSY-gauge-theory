import QlCoreProof
import QlResult
import QlTests

/-!
# Both closed chiralities have the compact polynomial span as a core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner
namespace ChargeLift
variable {T : Theory}

theorem cores : CoreClaim := by
  intro T s d a
  have e := dual_row d a
  have j := direct d a
  have k := (dotted d a).neg
  refine ⟨core s j k e,?_⟩
  rw [adjoint s j k e]
  exact core s k j e.symm

#print axioms ChargeLift.cores
end ChargeLift
