import TargetReconstruction.Rotation.Rate

/-! # Differentiation of bounded analytic integrals -/

namespace TargetReconstruction.Rotation.Word
open Complex MeasureTheory Filter Topology Metric Paper
noncomputable section

set_option maxHeartbeats 600000 in
lemma integral_diff {U : Set ℂ} (ho : IsOpen U) {z : ℂ} (hz : z ∈ U)
    {m : Measure Space} [IsFiniteMeasure m] {f : ℂ → Space → ℂ}
    (hc : ∀ w, Continuous (f w))
    (hf : ∀ᵐ q ∂m, DifferentiableOn ℂ (fun w => f w q) U ∧ ∀ w ∈ U, ‖f w q‖ ≤ 1) :
    HasDerivAt (fun w => ∫ q, f w q ∂m) (∫ q, deriv (fun w => f w q) z ∂m) z := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho z hz
  let df (w : ℂ) (q : Space) := deriv (fun t => f t q) w
  have hm : AEStronglyMeasurable (df z) m := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f := fun t q => t⁻¹ • (f (z+t) q - f z q))
    · intro t
      exact ((continuous_const (y := t⁻¹)).smul ((hc (z+t)).sub (hc z))).aestronglyMeasurable
    · filter_upwards [hf] with q hq
      exact (hasDerivAt_iff_tendsto_slope_zero (f := fun w => f w q) (x := z)).mp
        (hq.1.differentiableAt (ho.mem_nhds hz)).hasDerivAt
  have half : 0 < ε/2 := by positivity
  have sub (w : ℂ) (hw : w ∈ ball z (ε/2)) : closedBall w (ε/2) ⊆ U := by
    intro x hx
    apply he
    rw [mem_ball] at hw ⊢
    rw [mem_closedBall] at hx
    linarith [dist_triangle x w z]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := df)
    (ball_mem_nhds z half) (Eventually.of_forall fun w => (hc w).aestronglyMeasurable)
    ((integrable_const (1:ℝ)).mono' (hc z).aestronglyMeasurable ?_) hm ?_
    (integrable_const (1/(ε/2))) ?_).2
  · filter_upwards [hf] with q hq using hq.2 _ hz
  · filter_upwards [hf] with q hq
    intro w hw
    exact norm_deriv_le_of_forall_mem_sphere_norm_le half
      (hq.1.diffContOnCl_ball (sub w hw))
      fun x hx => hq.2 _ (sub w hw (sphere_subset_closedBall hx))
  · filter_upwards [hf] with q hq
    intro w hw
    exact (hq.1.differentiableAt (ho.mem_nhds (sub w hw (mem_closedBall_self half.le)))).hasDerivAt
