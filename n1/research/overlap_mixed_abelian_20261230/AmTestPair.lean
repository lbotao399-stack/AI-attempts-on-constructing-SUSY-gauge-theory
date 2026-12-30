import AmExchange
import AmTransfer

/-!
# The mixed form identity with a bounded operator on one side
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

theorem test_pair (s : Seed T) (a : Graded T) (h : Single T C)
    (q : A ∈ localPoly T) (j : D ∈ localPoly T) (d : IsAdj A D)
    (p : X ∈ localPoly T) (r : Y ∈ localPoly T) (e : IsAdj X Y) :
    ⟪(proj T (Y T.Ω) : T.H),(A (image s h) : T.H)⟫_ℂ =
    ⟪(D (image s (star_test s h)) : T.H),(proj T (X T.Ω) : T.H)⟫_ℂ := by
  have hw : Fixed T T.Ω := s.vacuum_trans
  have hu : Fixed T (image s h) := invariant s h
  exact (exchange s a p r e q d hw hu).trans (projected_right s h p j)

#print axioms MixedVacuum.test_pair
end MixedVacuum
