import VaIntegral
import VaNormalize

/-!
# A unique linear map of labels, without a choice of vacuum vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem values_unique : UniqueClaim := by
  intro T s b E p
  obtain ⟨k,_,u,_⟩ := unit_test
  rw [proj_unique p]
  have q := normalized s b u
  exact ⟨_,q,fun _ r => unique_values r q⟩

#print axioms SectorValue.values_unique
end SectorValue
