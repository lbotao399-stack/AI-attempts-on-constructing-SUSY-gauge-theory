import AmSplit
import AmTwistWord

/-!
# Even and odd adjoints remain compact local polynomials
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

theorem pos_mem (a : Graded T) (p : X ∈ localPoly T) : positive T X ∈ localPoly T :=
  (localPoly T).smul_mem _ ((localPoly T).add_mem p (twist_local a p))

theorem neg_mem (a : Graded T) (p : X ∈ localPoly T) : negative T X ∈ localPoly T :=
  (localPoly T).sub_mem p (pos_mem a p)

theorem negative_adj (d : IsAdj X Y) : IsAdj (negative T X) (negative T Y) := by
  intro v w
  simp only [negative,LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right,inner_sub_left,
    d v w,positive_adj d v w]

#print axioms MixedVacuum.pos_mem
#print axioms MixedVacuum.neg_mem
#print axioms MixedVacuum.negative_adj
end MixedVacuum
