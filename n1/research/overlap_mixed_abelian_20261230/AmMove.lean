import AmProject
import AmEnd

/-!
# The weak commutant also intertwines the invariant projection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B : T.H →L[ℂ] T.H}

theorem sent (s : Seed T) (h : Single T B) {x : T.H} (a : Fixed T x) : Fixed T (B x) := by
  intro t
  rw [← intertwine s h,a t]

theorem move_proj (s : Seed T) (h : Single T B) (v : T.H) :
    B (proj T v : T.H) = (proj T (B v) : T.H) := by
  apply fixed_eq (sent s h (fixed_proj v)) (fixed_proj _)
  intro w hw
  rw [test_proj hw,← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,
    test_proj (sent s (star_test s h) hw)]

#print axioms MixedVacuum.sent
#print axioms MixedVacuum.move_proj
end MixedVacuum
