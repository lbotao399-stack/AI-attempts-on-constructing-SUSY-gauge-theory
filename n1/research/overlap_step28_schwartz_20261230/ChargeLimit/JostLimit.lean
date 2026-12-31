import ChargeLimit.JostWindows
import ChargeLimit.SpectralContinuation

/-! A local continuity point can be recovered from product-test
boundary values. First take the distributional boundary with the test
fixed, then shrink the support. The estimate uses only unit mass
and joint continuity at the single point. -/
noncomputable section
open Paper Filter MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Wedge
open Physical Ordered Tubes
variable {k : ℕ} {l : Fin k → Paper.Field} {m : Word → ℂ} {A : ComplexPoints k → ℂ}

lemma probe_estimate (x : Points k) (n : ℕ) (g : Points k → ℂ) (c : ℂ) (ε : ℝ)
    (hi : Integrable fun y => packet (probes x n) y * g y)
    (h : ∀ y, dist y x ≤ node n → dist (g y) c ≤ ε) :
    dist (∫ y, packet (probes x n) y * g y) c ≤ ε := by
  let p := packet (probes x n)
  have hp : Integrable p := (packet_smooth _).continuous.integrable_of_hasCompactSupport
    (packet_compact fun i => ((bump (x i) n).hasCompactSupport_normed (μ:=volume)).comp_left
      (g:=Complex.ofReal) (by simp))
  have he : (∫ y, p y * c) = c := by rw [integral_mul_const,unit_mass,one_mul]
  have hd : (∫ y, p y * g y) - c = ∫ y, p y * (g y - c) := by
    simp_rw [mul_sub]
    rw [integral_sub hi (hp.mul_const _),he]
  rw [dist_eq_norm,hd]
  refine (norm_integral_le_of_norm_le (hp.norm.mul_const ε) ?_).trans ?_
  · filter_upwards with y
    rw [norm_mul]
    by_cases hy : p y = 0
    · simp [hy]
    have hb := h _ (probes_near x hy)
    rw [dist_eq_norm] at hb
    exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  rw [integral_mul_const,unit_norm_mass,one_mul]

theorem probe_limit (h : Boundary l m A) {x : Points k} {s : Set (Points k)} (hx : s ∈ 𝓝 x)
    (F : ℝ × Points k → ℂ) (hc : ContinuousAt F (0,x))
    (he : ∀ t : ℝ, 0 < t → ∀ y ∈ s, A (shifted t y) = F (t,y)) :
    Tendsto (fun n => m (tuple l (probes x n))) atTop (𝓝 (F (0,x))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hc'⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hx
  have ht := node_tendsto.mono_right nhdsWithin_le_nhds
  filter_upwards [ht.eventually (gt_mem_nhds hδ),ht.eventually (gt_mem_nhds hr)] with n hn hn'
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_tendsto ((h.2 (probes x n)).dist (tendsto_const_nhds (x:=F (0,x))))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℝ) hδ)]
    with t ht₁ ht₂
  apply probe_estimate x n _ _ _ (h.1 _ _ ht₁)
  intro y hy
  rw [he t ht₁ y (hs (mem_closedBall.mpr (hy.trans hn'.le)))]
  apply le_of_lt
  exact hc' (show dist (t,y) ((0:ℝ),x) < δ by
    rw [Prod.dist_eq]
    exact max_lt (mem_ball.mp ht₂) (hy.trans_lt hn))

end ChargeLimit.Wedge
