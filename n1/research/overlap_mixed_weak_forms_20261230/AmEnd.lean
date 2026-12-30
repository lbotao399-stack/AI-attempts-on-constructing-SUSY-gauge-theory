import AmProduct
import AmAction
import AmConverse
import AmStrong
import IrEnd

/-!
# Identify the weak commutant in a mixture before using locality
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B C : T.H →L[ℂ] T.H}

theorem strong (s : Seed T) (h : Single T B) : Strong T B :=
  MixedVacuum.extend s h (smooth s h) (smooth s (star_test s h))

theorem product (s : Seed T) (p : Single T B) (q : Single T C) : Single T (B.comp C) :=
  weak_of_strong s (strong_comp (strong s p) (strong s q))

theorem identify : Identification := by
  intro T s B
  exact ⟨⟨as_forms s,one_test s⟩,⟨action s,of_action s⟩,⟨strong s,weak_of_strong s⟩,
    intertwine s⟩

theorem separating : Separating := by
  intro T s B C h k e
  exact MixedVacuum.unique s (action s h) (action s k) e

#print axioms MixedVacuum.strong
#print axioms MixedVacuum.product
#print axioms MixedVacuum.identify
#print axioms MixedVacuum.separating
end MixedVacuum
