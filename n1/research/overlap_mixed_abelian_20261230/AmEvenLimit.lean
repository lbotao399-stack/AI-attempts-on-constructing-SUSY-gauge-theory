import AmCompression
import AmCrossWord

/-!
# A mixed matrix element for an even compact polynomial
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem even_limit (s : Seed T) (a : Graded T)
    (p : X ∈ localPoly T) (e : IsAdj X Y) (j : twist T X = X)
    (q : A ∈ localPoly T) (d : IsAdj A D)
    {w u : T.U.smooth} (hw : Fixed T w) (hu : Fixed T u) :
    ⟪(proj T (Y w) : T.H),(A u : T.H)⟫_ℂ =
    ⟪(D w : T.H),(proj T (X u) : T.H)⟫_ℂ :=
  plus_limit hw hu e d (cross s a p false j q)

#print axioms MixedVacuum.even_limit
end MixedVacuum
