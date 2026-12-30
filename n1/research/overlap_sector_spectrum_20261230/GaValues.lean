import GaLaws
import GaField
import GaAct

/-!
# Covariance of each field value using one compact normalized test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

theorem covariance : CovarianceClaim := by
  intro T M γ s h G m E p z q V a
  obtain ⟨f,k,t,_⟩ := SectorValue.unit_test
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v,rfl⟩ := G.surjective v
  rw [conjugate,SectorValue.normalized_test q t V,SectorValue.normalized_test q t (γ V),
    project_eq s h m p,transform_field s h m (project_eq s h m p v).symm a k]

#print axioms SectorSymmetry.covariance
end SectorSymmetry
