import VcRestrictAbelian
import VcProd

/-!
# The lift preserves multiplication and adjoints
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


theorem algebra : CornerAlgebra := by
  intro T s z y B C k l h j
  exact ⟨⟨dagger k,star_lift s k h⟩,
    ⟨compose k l,mul_lift s l h j⟩,fun a => commute s a k l h j,
    fun _ p => lift_unique s h p⟩

#print axioms VacuumCorner.algebra
end VacuumCorner
