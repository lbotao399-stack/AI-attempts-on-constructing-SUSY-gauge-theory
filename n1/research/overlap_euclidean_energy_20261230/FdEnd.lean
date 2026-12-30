import FdTarget
import FdStable
import FdGraded

/-!
# The compact weak reconstruction inputs imply the full field laws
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

theorem reconstruct : Target := by
  intro T W Y d u j b a m h p
  have r := u.elim (fun s => core W s d) id
  have z := adjoints W r b a
  have l := lorentz Y j b z h
  exact ⟨z,translations W r b m,regular W d r b a,l,graded Y j b z l p⟩

#print axioms FieldReconstruction.reconstruct
end FieldReconstruction
