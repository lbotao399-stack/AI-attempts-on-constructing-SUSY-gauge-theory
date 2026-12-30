import AmTotal
import MixProd
import IrDense

/-!
# A fixed-vector prescription determines a bounded operator
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B C : T.H →L[ℂ] T.H}

theorem on_omega {b : T.U.smooth}
    (p : ∀ A ∈ localPoly T, B (A T.Ω : T.H) = (A b : T.H)) :
    B (T.Ω : T.H) = (b : T.H) := p 1 (unit_poly T)

theorem of_action (s : Seed T) (h : Action T B) : Single T B := by
  obtain ⟨b,_,p⟩ := h
  intro V f g k e v u w _
  obtain ⟨A,m,rfl⟩ := (vector_iff _).mp u
  rw [p A m,← s.field_star V f g e]
  exact congrArg (fun y => ⟪(w : T.H),y⟫_ℂ) (p _ (mul_poly (field_poly T V f k) m))

theorem unique (s : Seed T) (h : Action T B) (j : Action T C) (e : B T.Ω = C T.Ω) :
    B = C := by
  obtain ⟨b,_,p⟩ := h
  obtain ⟨c,_,q⟩ := j
  rw [on_omega p,on_omega q] at e
  obtain rfl : b = c := Subtype.ext e
  exact ContinuousLinearMap.ext (congrFun
    (maps s B.continuous C.continuous fun A d => (p A d).trans (q A d).symm))

#print axioms MixedVacuum.on_omega
#print axioms MixedVacuum.of_action
#print axioms MixedVacuum.unique
end MixedVacuum
