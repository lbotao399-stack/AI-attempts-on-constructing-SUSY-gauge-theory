import ChargeLimit.RimSamples

/-! Positivity continues from a real sampling sequence. This is
a two-variable result. Positivity just on the diagonal of the
real sequence would not give the stated conclusion. -/
noncomputable section
open Filter Metric Complex
open scoped Topology ComplexConjugate ComplexOrder
namespace ChargeLimit.Reflection
open Ordered

structure AnalyticKernel (K : ℂ → ℂ → ℂ) : Prop where
  continuous : ContinuousOn (Function.uncurry K) (disk ×ˢ disk)
  left : ∀ w ∈ disk, DifferentiableOn ℂ (fun v => K v w) disk
  right : ∀ v ∈ disk, DifferentiableOn ℂ (K v) disk

variable {K : ℂ → ℂ → ℂ} {R : ℝ} {z : ℂ}

def Formula.quadratic (q : Formula) (K : ℂ → ℂ → ℂ) : ℂ :=
  q.bar.sample (fun v => q.sample (K v))

lemma AnalyticKernel.bound (h : AnalyticKernel K) (hu : R < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall (0:ℂ) R, ∀ y ∈ closedBall (0:ℂ) R, ‖K x y‖ ≤ M := by
  have hs : closedBall (0:ℂ) R ⊆ disk := closedBall_subset_ball hu
  have hc := isCompact_closedBall (0:ℂ) R
  obtain ⟨M,hM⟩ := (hc.prod hc).exists_bound_of_continuousOn
    (h.continuous.mono (Set.prod_mono hs hs))
  exact ⟨max M 0,le_max_right _ _,fun x hx y hy => (hM (x,y) ⟨hx,hy⟩).trans (le_max_left _ _)⟩

lemma AnalyticKernel.estimate (h : AnalyticKernel K) (hR : 1/2 < R) (hu : R < 1)
    (hz : z ∈ ball (0:ℂ) R) (q : Formula) {M : ℝ} (hm : 0 ≤ M)
    (hb : ∀ x ∈ closedBall (0:ℂ) R, ∀ y ∈ closedBall (0:ℂ) R, ‖K x y‖ ≤ M) :
    ‖q.quadratic K - K (conj z) z‖ ≤
      R * (‖q.sum R - weight R z‖ * (R * (‖q.sum R‖ * M))) +
      R * (‖q.sum R - weight R z‖ * M) := by
  let f := fun v => q.sample (K v)
  have hf : DifferentiableOn ℂ f disk :=
    DifferentiableOn.fun_sum fun i _ => (h.left _ (node_unit i)).const_mul (q.coeff i)
  have hf' : ∀ x ∈ sphere (0:ℂ) R, ‖f x‖ ≤ R * (‖q.sum R‖ * M) := fun x hx =>
    q.sample_bound hR hu (h.right x (rim_sub hu hx))
      fun y hy => hb x (sphere_subset_closedBall hx) y (sphere_subset_closedBall hy)
  have hc := conj_inside hz
  have hd := h.right _ ((closedBall_subset_ball hu) (ball_subset_closedBall hc))
  have hr : 0 ≤ R := by linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f (conj z)) _).trans (add_le_add ?_ ?_)
  · exact (q.bar.sample_error hR hu hc hf hf').trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (q.bar_bound hR hz)
        (by positivity)) hr)
  exact q.sample_error hR hu hz hd
    fun y hy => hb _ (ball_subset_closedBall hc) y (sphere_subset_closedBall hy)

theorem AnalyticKernel.limit (h : AnalyticKernel K) (hz : z ∈ disk) :
    ∃ q : ℕ → Formula, Tendsto (fun i => (q i).quadratic K) atTop (𝓝 (K (conj z) z)) := by
  obtain ⟨R,hR,hu⟩ := exists_between (max_lt (by norm_num : (1:ℝ)/2 < 1) (mem_ball.mp hz))
  obtain ⟨hr,hw⟩ := max_lt_iff.mp hR
  have hx := mem_ball.mpr hw
  obtain ⟨q,hq⟩ := formulas hx
  obtain ⟨M,hm,hb⟩ := h.bound hu
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp hq
  refine ⟨q,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => h.estimate hr hu hx (q i) hm hb) ?_
  simpa using ((ht.mul ((hq.norm.mul_const M).const_mul R)).const_mul R).add
    ((ht.mul_const M).const_mul R)

theorem AnalyticKernel.positive (h : AnalyticKernel K)
    (hp : ∀ q : Formula, 0 ≤ q.quadratic K) (hz : z ∈ disk) : 0 ≤ K (conj z) z := by
  obtain ⟨q,hq⟩ := h.limit hz
  exact ge_of_tendsto hq (Eventually.of_forall fun i => hp (q i))

end ChargeLimit.Reflection
