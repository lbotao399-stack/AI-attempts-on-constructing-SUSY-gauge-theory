import FrozenLog.Exact
import AxialCopies.Operator

/-! Control the actual relative logarithm by the physical chord on the chosen sheet. All constants are fixed before the background and the lattice. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {U V : SU2} {c t D : ℝ}

theorem local_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ U : SU2, chord U ≤ 2*sheet →
      ‖logarithm (fundamental U)‖ ≤ K * chord U := by
  have d := HeldChart.smooth_log.continuous_fderiv (by simp)
  let r := 4*sheet
  have hr : 0 ≤ r := mul_nonneg (by norm_num) sheet_pos.le
  obtain ⟨K,k⟩ := (isCompact_closedBall (1:Mat2) r).exists_bound_of_continuousOn d.continuousOn
  have m : (1:Mat2) ∈ Metric.closedBall 1 r := Metric.mem_closedBall_self hr
  have nn := (norm_nonneg _).trans (k _ m)
  refine ⟨K*2,by positivity,fun U hu => ?_⟩
  have b : fundamental U ∈ Metric.closedBall 1 r := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (AxialCopies.row_chord U).trans (by unfold r; linarith)
  have t := (convex_closedBall (1:Mat2) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => HeldChart.smooth_log.differentiable (by simp) y) k m b
  rw [HeldChart.log_one,sub_zero] at t
  rw [mul_assoc]
  exact t.trans (mul_le_mul_of_nonneg_left (AxialCopies.row_chord U) nn)

def width := local_bound.choose

theorem width_nn : 0 ≤ width := local_bound.choose_spec.1

theorem chord_log (hu : chord U ≤ 2*sheet) :
    square (logarithm (fundamental U)) ≤ (2*width*chord U)^2 := by
  have z := local_bound.choose_spec.2 U hu
  refine (square_norm _).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) z 2) (by norm_num : (0:ℝ) ≤ 3)).trans ?_)
  change 3*(width*chord U)^2 ≤ _
  nlinarith [sq_nonneg (width*chord U)]

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.local_bound
#print axioms XuGap.FrozenLog.width
#print axioms XuGap.FrozenLog.width_nn
#print axioms XuGap.FrozenLog.chord_log
