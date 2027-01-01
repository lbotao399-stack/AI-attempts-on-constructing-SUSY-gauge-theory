import TargetOverlapRow.Uniform

/-! Dualizing the operator bound pays the Euclidean cost of the whole follower without summing a basis. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
variable {n : Type*} [Fintype n] [DecidableEq n]

open Matrix

theorem euclidean (A : Op n) (v : n → ℂ) :
    ∑ k, ‖∑ l, v l * A l k‖ ^ 2 ≤ ‖A‖^2 * ∑ i, ‖v i‖ ^ 2 := by
  have h := Matrix.l2_opNorm_mulVec Aᴴ (WithLp.toLp 2 (star v))
  rw [Matrix.l2_opNorm_conjTranspose, WithLp.ofLp_toLp, ← Matrix.star_vecMul] at h
  have t := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at t
  change (∑ x, ‖star (v ᵥ* A) x‖ ^ 2) ≤ ‖A‖^2 * ∑ i, ‖star v i‖ ^ 2 at t
  simpa only [Pi.star_apply,
    norm_star, Matrix.vecMul, dotProduct] using t

theorem row_error (cut : Paper.Lattice N) (V : GaugeField N)
    (e : Paper.Lattice N × Fin 4) (a : Fin 3) (m : ℕ) (h : Regular V)
    (v : Component N → ℂ)
    (d : ∀ x : Component N, v x ≠ 0 → far m x.1 e) :
    ∑ k, ‖∑ l, v l * overlapSlope cut V e a l k‖ ^ 2 ≤
      (amplitude * rate^m)^2 * ∑ i, ‖v i‖ ^ 2 := by
  let A := overlapSlope cut V e a - approxSlope cut V e a m
  have u : ∀ l k, v l * overlapSlope cut V e a l k = v l * A l k := by
    intro l k
    by_cases h' : v l = 0
    · simp [h']
    simp only [A, Matrix.sub_apply, approx_zero cut V e a m l k (.inl (d l h')), sub_zero]
  simp_rw [u]
  exact (euclidean A v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (uniform cut V e a m h) 2) (by positivity))

end
end TargetOverlapRow

#print axioms TargetOverlapRow.euclidean
#print axioms TargetOverlapRow.row_error
