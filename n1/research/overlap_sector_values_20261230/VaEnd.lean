import VaTarget
import VaUnique
import VaAlgebra
import VaDimension
import VaDerivative
import VaVariations
import VaInvariant

/-!
# The unique operator-valued normalization of all Schwartz fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem values : Target := by
  intro T s a b d r t E p
  have c := on_fixed b
  obtain ⟨z,q,k⟩ := values_unique (T := T) s.field_trans c E p
  refine ⟨z,⟨q,algebra s a E p z q,derivative d E p z q,variation r E p z q,
    (rotation t E p z q).1,(rotation t E p z q).2,dimension z q,?_⟩,fun _ y => k _ y.1⟩
  intro V
  obtain ⟨C,r,u,g⟩ := c V
  exact ⟨C,r,u,norm_control p z q V C r u g⟩

#print axioms SectorValue.values
end SectorValue
