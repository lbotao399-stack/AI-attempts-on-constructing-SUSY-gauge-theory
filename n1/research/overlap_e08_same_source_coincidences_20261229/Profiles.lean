import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CoincidentSource
set_option maxHeartbeats 1000000

open Finset

variable {V E : Type*} [AddCommGroup V] [AddCommGroup E]

/-- The two possible placements of the test derivative. -/
def move (D G : V →+ V) : V →+ V := D.comp G - G.comp D

theorem ordered_move (D G : V →+ V) (ϕ : V) :
    (move D G) ϕ = D (G ϕ) - G (D ϕ) := by rfl

theorem compound_move (D G H : V →+ V) (ϕ : V) :
    (move D (G.comp H)) ϕ = (move D G) (H ϕ) + G ((move D H) ϕ) := by
  simp only [ordered_move, AddMonoidHom.comp_apply, map_sub]
  abel

theorem absent_move (D : V →+ V) (ϕ : V) :
    (move D (AddMonoidHom.id V)) ϕ = 0 := by
  simp [ordered_move]

/-- A residual singleton plus a current on the profiled difference
    has a finite commutator, even when the final limit is the same. -/
theorem three_terms (P R : V →+ E) (D G : V →+ V) (ϕ : V) :
    P (G (D ϕ)) + R (G ϕ) - P (D (G ϕ)) =
      R (G ϕ) - P ((move D G) ϕ) := by
  rw [ordered_move, map_sub]
  abel

/-- Preserve both shifted values even when the mask itself has no
    ordinary derivative on the sites of interest. -/
theorem both_shifts {R : Type*} [CommRing R] (m gHi gLo uHi uLo : R) :
    gHi*uHi - gLo*uLo - m*(uHi-uLo) = (gHi-m)*uHi - (gLo-m)*uLo := by ring

/-- The scalar comparison keeps the unmarked term in full. -/
theorem scalar_rule {R : Type*} [CommRing R] (m c g : R) :
    m + g * (c-m) = c - (1-g)*(c-m) := by ring

/-- Numerical or physical derivatives with different nonempty incidence
    sets commute when the corresponding operators do. -/
theorem opposite_order (D F G : V →+ V) (ϕ : V)
    (h : ∀ v, D (F v) = F (D v)) :
    (move D G) (F ϕ) + D ((move F G) ϕ) =
      (move F G) (D ϕ) + F ((move D G) ϕ) := by
  simp only [ordered_move, map_sub, h]
  abel

/-- This intersection correction is needed at even one numerical
    contact with two incidences. -/
theorem intersection {R : Type*} [CommRing R] (f g r : R) :
    (1-f)*(1-g)*r = r - f*r - g*r + f*g*r := by ring

#print axioms Overlap.CoincidentSource.move
#print axioms Overlap.CoincidentSource.ordered_move
#print axioms Overlap.CoincidentSource.compound_move
#print axioms Overlap.CoincidentSource.absent_move
#print axioms Overlap.CoincidentSource.three_terms
#print axioms Overlap.CoincidentSource.both_shifts
#print axioms Overlap.CoincidentSource.scalar_rule
#print axioms Overlap.CoincidentSource.opposite_order
#print axioms Overlap.CoincidentSource.intersection

end Overlap.CoincidentSource
