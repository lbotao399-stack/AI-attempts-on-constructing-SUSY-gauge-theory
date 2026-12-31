import AxialCopies.Norm
import AxialCopies.Choice

/-! Bound the unnormalized connector mean on the closed template ball by the derivative of the actual smooth mean. The bound is independent of link placement and period. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]
open Filter Topology
open scoped Matrix.Norms.Operator
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PatchGap (Input Bond price)
variable {N F C : ℕ} {δ : ℝ}

theorem mean_bound (b : Bond S T I) (N : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x : Input S T I, ‖x‖ ≤ (b.estimate N).radius →
      ‖b.mean x - 1‖ ≤ c * ‖x‖ := by
  let r := (b.estimate N).radius
  have h : 0 < r := (b.estimate N).pos
  have d := b.smooth_mean.continuous_fderiv (by simp)
  obtain ⟨c,w⟩ := (isCompact_closedBall (0:Input S T I) r).exists_bound_of_continuousOn
    d.continuousOn
  have m : (0:Input S T I) ∈ Metric.closedBall 0 r := by simpa using h.le
  refine ⟨c,(norm_nonneg _).trans (w _ m),fun x hx => ?_⟩
  have v := (convex_closedBall (0:Input S T I) r).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => b.smooth_mean.differentiable (by simp) y) w m
    (show x ∈ Metric.closedBall 0 r by rwa [Metric.mem_closedBall,dist_zero_right])
  rwa [b.mean_origin,sub_zero] at v

def meanCost (b : Bond S T I) (N : ℕ) := 2*conversion*(mean_bound b N).choose

theorem meanCost_nn (b : Bond S T I) (N : ℕ) : 0 ≤ meanCost b N :=
  mul_nonneg (mul_nonneg (by norm_num) conversion_nn) (mean_bound b N).choose_spec.1

theorem normalized_bound (b : Bond S T I) (N : ℕ) {x : Input S T I} {g : SU2}
    (a : 0 < PatchGap.squared (b.mean x))
    (e : fundamental g = PatchGap.normalize (b.mean x)) (h : ‖x‖ ≤ (b.estimate N).radius) :
    chord g ≤ meanCost b N * ‖x‖ := by
  refine (radius_distance a e).trans ?_
  rw [meanCost,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((convert_norm _).trans
    (mul_le_mul_of_nonneg_left ((mean_bound b N).choose_spec.2 x h) conversion_nn)) (by norm_num)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.mean_bound
#print axioms XuGap.AxialCopies.meanCost
#print axioms XuGap.AxialCopies.meanCost_nn
#print axioms XuGap.AxialCopies.normalized_bound
