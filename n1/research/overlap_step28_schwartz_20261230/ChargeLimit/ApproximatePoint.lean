import ChargeLimit.PointKernel

/-! Normalized bumps recover a function continuous just in the
ordered chamber. Its values outside this open set play no role. -/
noncomputable section
open Paper Filter MeasureTheory Complex
open scoped Topology
namespace ChargeLimit.Ordered
variable {k : ℕ} {x : Points k} {F : Points k → ℂ}

lemma point_integrable (n : ℕ) (hn : tsupport (kernel x n) ⊆ chamber k)
    (h : ContinuousOn F (chamber k)) : Integrable (fun y => pointTest x n y * F y) := by
  apply Continuous.integrable_of_hasCompactSupport
  · refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y ∈ tsupport (kernel x n)
    · exact (pointTest x n).continuous.continuousAt.mul
        (h.continuousAt ((chamber_open _).mem_nhds (hn hy)))
    · refine (continuousAt_const (y:=(0:ℂ))).congr ?_
      filter_upwards [(isClosed_tsupport (kernel x n)).isOpen_compl.mem_nhds hy] with t ht
      simp [image_eq_zero_of_notMem_tsupport ht]
  · exact ((((window x n).hasCompactSupport_normed (μ:=volume)).comp_left
      (g:=Complex.ofReal) (by simp))).mul_right

lemma point_limit (hx : x ∈ chamber k) (h : ContinuousOn F (chamber k)) :
    Tendsto (fun n => ∫ y, pointTest x n y * F y) atTop (𝓝 (F x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : ∀ᶠ y in 𝓝 x, ‖F y-F x‖ < ε/2 := by
    have ht := h.continuousAt ((chamber_open _).mem_nhds hx)
    simpa only [Metric.mem_ball,dist_eq_norm] using
      ht.eventually (Metric.ball_mem_nhds (F x) (half_pos hε))
  filter_upwards [window_tendsto x (inter_mem ((chamber_open _).mem_nhds hx) hc)] with n hn
  have hi : Integrable (kernel x n) := (window x n).integrable_normed
  have he : (∫ y, (kernel x n y : ℂ) * F x) = F x := by
    rw [integral_mul_const,integral_complex_ofReal,kernel,ContDiffBump.integral_normed,ofReal_one,
      one_mul]
  have hw := point_integrable (x:=x) n (fun y hy => (hn hy).1) h
  have hd : (∫ y, pointTest x n y * F y) - F x =
      ∫ y, (kernel x n y : ℂ) * (F y - F x) := by
    simp_rw [mul_sub]
    rw [integral_sub _ (hi.ofReal.mul_const _),he]
    · rfl
    · exact hw
  rw [dist_eq_norm,hd]
  refine (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) ?_).trans_lt ?_
  · filter_upwards with y
    have hp : 0 ≤ kernel x n y := (window x n).nonneg_normed _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hp]
    by_cases hy : y ∈ tsupport (kernel x n)
    · exact mul_le_mul_of_nonneg_left (hn hy).2.le hp
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · rw [integral_mul_const,kernel,ContDiffBump.integral_normed,one_mul]
    exact half_lt_self hε

end ChargeLimit.Ordered
