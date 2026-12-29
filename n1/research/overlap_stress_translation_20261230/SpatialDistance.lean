import GoT.Defs

/-!
# Spatial distance and the support margin
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

def spatial (x : E4) : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun k => x k.succ

theorem spatial_norm (x : E4) : ‖spatial x‖ = √(spaceSq x) := by
  simp [spatial, EuclideanSpace.norm_eq, spaceSq, Real.norm_eq_abs]

theorem spatial_sub (x y : E4) : spatial (x - y) = spatial x - spatial y := rfl

theorem margin {x y : E4} {ρ τ r : ℝ} (m : 2 * ρ + τ < r)
    (d : |y 0| + √(spaceSq y) < ρ) (a : |x 0| ≤ τ)
    (b : r ≤ √(spaceSq x)) : (x 0 - y 0)^2 < spaceSq (x - y) := by
  have tri := norm_sub_norm_le (spatial x) (spatial y)
  rw [← spatial_sub, spatial_norm, spatial_norm, spatial_norm] at tri
  have z := abs_sub (x 0) (y 0)
  have e : |x 0 - y 0| < √(spaceSq (x-y)) := by
    linarith [abs_nonneg (y 0),Real.sqrt_nonneg (spaceSq y)]
  exact (Real.lt_sqrt (abs_nonneg _)).mp e |>.trans_eq' (sq_abs _).symm

#print axioms LocalStress.spatial
#print axioms LocalStress.spatial_norm
#print axioms LocalStress.spatial_sub
#print axioms LocalStress.margin
end LocalStress
