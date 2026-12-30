import AmClaim
import MixProd

/-!
# The strong tests are stable under products on the common domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B C : T.H →L[ℂ] T.H}

theorem weak_of_strong (s : Seed T) (h : Strong T B) : Single T B := by
  intro V f g k e v _ w _
  obtain ⟨u,a,p⟩ := h v
  rw [p _ (field_poly T V f k),← a,s.field_star V f g e]

theorem strong_comp (h : Strong T B) (p : Strong T C) : Strong T (B.comp C) := by
  intro v
  obtain ⟨u,a,r⟩ := p v
  obtain ⟨w,d,j⟩ := h u
  refine ⟨w,by rw [d,a];rfl,?_⟩
  intro A q
  rw [ContinuousLinearMap.comp_apply,r A q,j A q]

#print axioms MixedVacuum.weak_of_strong
#print axioms MixedVacuum.strong_comp
end MixedVacuum
