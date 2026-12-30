import FdRegular
import FdMove

/-!
# The dense translation-stable formulation of reconstruction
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

theorem stable : StableClaim := by
  intro T W s d e a m
  have r := core W s d
  have b := bound e
  exact ⟨adjoints W r b a,translations W r b m,regular W d r b a⟩

#print axioms FieldReconstruction.stable
end FieldReconstruction
