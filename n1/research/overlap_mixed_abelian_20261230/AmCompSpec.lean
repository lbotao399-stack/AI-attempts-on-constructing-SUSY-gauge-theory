import AmLocality

/-!
# The compressed algebra before weak closure
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}


def Projection (T : Theory) (E : T.H → T.U.smooth) : Prop :=
  ∀ v, Fixed T (E v) ∧ ∀ u, Fixed T u → ⟪u,(E v : T.H)⟫_ℂ = ⟪u,v⟫_ℂ

def Compressed : Prop :=
  ∀ {T : Theory}, Seed T → Graded T →
    ∀ E : T.H → T.U.smooth, Projection T E →
    (∀ X ∈ localPoly T, (∀ v : T.U.smooth, T.U.lor (-1) (X v) =
      -(X ⟨T.U.lor (-1) v,PoincareRep.lor_mem v.2 (-1)⟩ : T.H)) →
        ∀ u : T.U.smooth, Fixed T u → E (X u) = 0) ∧
    (∀ X ∈ localPoly T, ∀ A ∈ localPoly T, ∀ u : T.U.smooth, Fixed T u →
        E (X (E (A u))) = E (A (E (X u)))) ∧
    (∀ u : T.H, Fixed T u → ∀ ε : ℝ, 0 < ε →
        ∃ X ∈ localPoly T, ‖(E (X T.Ω) : T.H) - u‖ < ε)

#print axioms MixedVacuum.Projection
#print axioms MixedVacuum.Compressed
end MixedVacuum
