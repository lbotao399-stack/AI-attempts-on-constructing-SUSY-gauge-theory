import AmCompression
import AmVanish
import AmParityPair
import AmCrossWord

/-!
# No odd compression on any invariant vector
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

theorem odd_zero (s : Seed T) (a : Graded T)
    (p : X ∈ localPoly T) (r : Y ∈ localPoly T) (e : IsAdj X Y)
    {u : T.U.smooth} (hu : Fixed T u) :
    (proj T (negative T X u) : T.H) = 0 := by
  have k := cross s a (neg_mem a p) true (negative_twist T X) (neg_mem a r)
  rw [if_pos rfl,negative_twist] at k
  exact minus_zero (minus_limit hu (negative_adj e) k)

theorem pos_proj (s : Seed T) (a : Graded T)
    (p : X ∈ localPoly T) (r : Y ∈ localPoly T) (e : IsAdj X Y)
    {u : T.U.smooth} (hu : Fixed T u) :
    (proj T (positive T X u) : T.H) = (proj T (X u) : T.H) := by
  apply fixed_eq (fixed_proj _) (fixed_proj _)
  intro z hz
  have t := test_proj hz (negative T X u)
  rw [odd_zero s a p r e hu,inner_zero_right,negative,LinearMap.sub_apply,
    Submodule.coe_sub,inner_sub_right] at t
  rw [test_proj hz,test_proj hz]
  exact (sub_eq_zero.mp t.symm).symm

#print axioms MixedVacuum.odd_zero
#print axioms MixedVacuum.pos_proj
end MixedVacuum
