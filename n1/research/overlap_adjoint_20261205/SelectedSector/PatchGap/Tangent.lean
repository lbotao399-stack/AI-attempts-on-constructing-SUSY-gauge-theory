import PatchGap.Gauge

/-! The inverse letter places the adjoint impulse on the right. This is the orthogonal input change for the vertex of the stored positive link. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualU1GaugeAdmissionU01 Matrix

variable [NeZero n] (g : Site n → SU2) (V : Config n) (z : Coordinate n)

theorem gauge_tangent (e : Link n × Bool) :
    ∑ i, rot (g z.1.1) i z.2 • tangent (gauge g V) (z.1,i) e =
      wrap (g (start e)) (g (finish e)) (tangent V z e) := by
  by_cases he : e.2 = true
  · simp only [start,finish,tangent,if_pos he,← smul_mul_assoc,← Finset.sum_mul]
    rw [rotate_impulse,gauge_matrix,wrap_mul]
  simp only [start,finish,tangent,if_neg he,smul_neg,← mul_smul_comm,Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  rw [rotate_impulse,gauge_matrix,wrap_star,wrap_mul,wrap_neg]

omit [NeZero n] in
theorem joined (a b c : SU2) (M N : Mat2) (f h : Fin 3 → Mat2) (q : Fin 3 → ℝ) :
    (∑ i, q i • (f i * wrap b c N + wrap a b M * h i)) =
    (∑ i, q i • f i) * wrap b c N + wrap a b M * ∑ i, q i • h i := by
  simp only [smul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.gauge_tangent
#print axioms XuGap.PatchGap.joined
