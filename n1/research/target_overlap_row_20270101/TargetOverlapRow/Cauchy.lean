import TargetOverlapRow.Analytic

/-! The angular series error controls its directional derivative with a uniform radius. -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
attribute [local instance] opCStarAlgebra
variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem radius {A H : Op n} (s : Safe A) (h : 0 < ‖H‖) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / (256 * ‖H‖)) :
    ‖A + z • H‖ ≤ 17 ∧ ‖slack (A + z • H)‖ < rate := by
  apply at_shift s
  rw [norm_smul]
  calc
    ‖z‖ * ‖H‖ ≤ 1 / (256 * ‖H‖) * ‖H‖ := mul_le_mul_of_nonneg_right hz h.le
    _ = 1 / 256 := by field_simp

theorem complex_derivative {A H : Op n} (s : Safe A) (h : 0 < ‖H‖) (m : ℕ) :
    ‖_root_.deriv (fun z : ℂ => projector (A + z • H) - approxP (A + z • H) m) 0‖ ≤
      139264 * ‖H‖ * rate^m := by
  let R := 1 / (256 * ‖H‖)
  have hd : Metric.closedBall (0:ℂ) R ⊆ good A H := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (radius s h hz).2
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by unfold R; positivity : 0 < R)
    ((residual A H m).diffContOnCl_ball hd) (C := 544 * rate^m) ?_).trans ?_
  swap
  · unfold R
    exact le_of_eq (by rw [div_div_eq_mul_div, div_one]; ring)
  intro z hz
  rw [Metric.mem_sphere, dist_zero_right] at hz
  have g := radius s h hz.le
  refine (projector_tail m g.2.le rate_lt).trans ?_
  have e : (1-rate)⁻¹ = 1024 := by norm_num [rate]
  rw [e]
  have t := pow_nonneg rate_pos.le m
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right g.1
    (by norm_num : (0:ℝ) ≤ 32)) (by positivity : 0 ≤ rate^m * 1024)).trans (by
      exact le_of_eq (by ring))

end
end TargetOverlapRow

#print axioms TargetOverlapRow.radius
#print axioms TargetOverlapRow.complex_derivative
