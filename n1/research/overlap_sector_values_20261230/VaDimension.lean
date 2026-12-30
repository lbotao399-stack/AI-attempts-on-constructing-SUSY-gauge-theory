import VaRules
import VcEnd

/-!
# Operator norm control in any finite-dimensional normed label coordinates
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem dimension : DimensionClaim := by
  intro T E z _ n F _ _ _ b
  let l := z.comp ((T.dim n).subtype.comp b.toLinearMap)
  let c : F →L[ℂ] (T.H →L[ℂ] T.H) := ⟨l,l.continuous_of_finiteDimensional⟩
  exact ⟨‖c‖,norm_nonneg c,c.le_opNorm⟩

#print axioms SectorValue.dimension
end SectorValue
