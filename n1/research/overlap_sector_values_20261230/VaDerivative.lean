import VaNormalize
import VaRules

/-!
# Derivative labels have zero value for the original time convention
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem derivative : DerivativeClaim := by
  intro T d E e z q μ V
  obtain ⟨k,_,h,_⟩ := unit_test
  rw [proj_unique e] at q
  have r := d V μ k (dt μ k) (dt_apply μ k)
  have t := integral_der k (dt μ k) (EuclideanSpace.single μ 1) (dt_apply μ k)
  apply ContinuousLinearMap.ext
  intro v
  rw [normalized_test q h,r,LinearMap.smul_apply,Submodule.coe_smul,scale,
    Submodule.coe_smul,q,t,zero_smul,smul_zero]
  rfl

#print axioms SectorValue.derivative
end SectorValue
