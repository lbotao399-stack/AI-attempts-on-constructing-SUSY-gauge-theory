import AmExchange
import AmPairing

/-!
# The adjoint correspondence is isometric on projected local vectors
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

theorem pair_proj (s : Seed T) (a : Graded T)
    (p : X ∈ localPoly T) (r : Y ∈ localPoly T) (e : IsAdj X Y) :
    Paired T (proj T (X T.Ω)) (proj T (Y T.Ω)) := by
  refine ⟨fixed_proj _,fixed_proj _,?_⟩
  intro A q D _ d
  have h : Fixed T T.Ω := s.vacuum_trans
  exact exchange s a p r e q d h h

theorem norm_proj (s : Seed T) (a : Graded T)
    (p : X ∈ localPoly T) (r : Y ∈ localPoly T) (e : IsAdj X Y) :
    ‖(proj T (Y T.Ω) : T.H)‖ = ‖(proj T (X T.Ω) : T.H)‖ :=
  plus_norm ((pair_proj s a p r e).2.2 Y r X p e.symm)

#print axioms MixedVacuum.pair_proj
#print axioms MixedVacuum.norm_proj
end MixedVacuum
