import VcEnd
import GoT.Lib.Shrink

/-!
# A single real compactly supported normalization for all fields
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

theorem unit_test : ∃ f : Test, HasCompactSupport f ∧ (∫ x, f x) = 1 ∧ ∀ x, f x = conj (f x) := by
  obtain ⟨e,h⟩ := exists_shrinks 0
  obtain ⟨p,k,d⟩ := h 0
  refine ⟨e 0,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) d,k,?_⟩
  intro x
  exact Complex.ext rfl (by simp [(p x).2])

#print axioms SectorValue.unit_test
end SectorValue
