import AmTotal
import AmPaired

/-!
# Move through a polynomial on a local ket if its image is smooth
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

theorem core (s : Seed T) {B : T.H →L[ℂ] T.H} (h : Single T B)
    {v : T.U.smooth} (a : v ∈ T.localVectors) {u : T.U.smooth} (j : B v = (u : T.H))
    {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) :
    B (A v : T.H) = (A u : T.H) := by
  obtain ⟨D,_,e,b⟩ := paired s h p
  apply total s
  intro Y q
  have y : Y T.Ω ∈ T.localVectors := (vector_iff _).mpr ⟨Y,q,rfl⟩
  rw [b v a _ y,j,e]

#print axioms MixedVacuum.core
end MixedVacuum
