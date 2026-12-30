import AmCore
import AmInvariant
import AmFixed
import AmTranslate

/-!
# A single vacuum vector fixes all compact polynomial images
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B : T.H →L[ℂ] T.H}

theorem action (s : Seed T) (h : Single T B) : Action T B := by
  have z := invariant s h
  refine ⟨⟨_,smooth_fixed z⟩,z,?_⟩
  intro A p
  exact core s h (omega_mem T) rfl p

theorem intertwine (s : Seed T) (h : Single T B) :
    ∀ x v, B (T.U.trans x v) = T.U.trans x (B v) := covariance s (action s h)

theorem smooth (s : Seed T) (h : Single T B) (u : T.U.smooth) :
    B (u : T.H) ∈ T.U.smooth := preserves (intertwine s h) u

#print axioms MixedVacuum.action
#print axioms MixedVacuum.intertwine
#print axioms MixedVacuum.smooth
end MixedVacuum
