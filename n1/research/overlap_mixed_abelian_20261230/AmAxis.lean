import MixEscape
import MixSpace

/-!
# Use a single spatial ray for the two signs of the displacement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing
namespace MixedVacuum
variable {T : Theory}

def ray (t : ℝ) : E4 := EuclideanSpace.single 1 t

theorem ray_escape :
    Tendsto (fun t => √(spaceSq (ray t)) - |ray t 0|) atTop atTop := by
  have e (t : ℝ) : spaceSq (ray t) = t^2 := by
    simp [spaceSq,ray,Fin.sum_univ_succ,EuclideanSpace.single_apply]
  simp_rw [e,Real.sqrt_sq_eq_abs]
  refine tendsto_atTop_mono (f := fun t : ℝ => t) ?_ tendsto_id
  intro t
  simpa [ray,EuclideanSpace.single_apply] using le_abs_self t

theorem ray_norm : Tendsto (fun t => ‖ray t‖) atTop atTop := escape_norm ray_escape

#print axioms MixedVacuum.ray
#print axioms MixedVacuum.ray_escape
#print axioms MixedVacuum.ray_norm
end MixedVacuum
