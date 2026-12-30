import Mathlib

/-! # Two facts about one complex variable

A holomorphic function on a connected open set is known when it is known on a piece of the imaginary axis. An integral over a compact set
of functions that are holomorphic in `z` and continuous in both variables is holomorphic. -/

noncomputable section

open scoped Topology
open MeasureTheory Filter Complex Set Function

namespace RealFlux

theorem eq_of_axis {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) {s₀ : ℝ} (h0 : (s₀ * I : ℂ) ∈ U) (h : ∀ᶠ s : ℝ in 𝓝 s₀, f (s * I) = g (s * I)) : EqOn f g U := by
  have t : Tendsto (fun s : ℝ => (s * I : ℂ)) (𝓝[≠] s₀) (𝓝[≠] (s₀ * I : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto (by fun_prop) s₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs e
    exact hs (by simpa using e)
  have a := ((hf.sub hg).analyticOnNhd hU).eqOn_zero_of_preconnected_of_frequently_eq_zero hc h0
    (t.frequently ((h.filter_mono nhdsWithin_le_nhds).mono fun s hs => by simp [hs]).frequently)
  exact fun z hz => sub_eq_zero.1 (a hz)

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]

theorem holo_integral {U : Set ℂ} (hU : IsOpen U) {S : Set X} (hS : IsCompact S) (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    {Φ : ℂ → X → ℂ} (hc : ContinuousOn (uncurry Φ) (U ×ˢ S)) (hd : ∀ x ∈ S, DifferentiableOn ℂ (fun z => Φ z x) U) :
    DifferentiableOn ℂ (fun z => ∫ x in S, Φ z x ∂μ) U := by
  intro z₀ hz₀
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 hU z₀ hz₀
  have sub : Metric.closedBall z₀ (r / 2) ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hr
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ (r / 2)).prod hS).exists_bound_of_continuousOn (hc.mono (prod_mono sub Subset.rfl))
  have fin : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS.measure_lt_top⟩
  have meas : ∀ z ∈ U, AEStronglyMeasurable (Φ z) (μ.restrict S) := fun z hz =>
    ContinuousOn.aestronglyMeasurable (hc.comp (f := fun x => (z, x)) (by fun_prop) fun x hx => ⟨hz, hx⟩) hS.measurableSet
  have small : ∀ z ∈ Metric.ball z₀ (r / 4), Metric.closedBall z (r / 4) ⊆ Metric.closedBall z₀ (r / 2) := fun z hz =>
    Metric.closedBall_subset_closedBall' (by have := Metric.mem_ball.1 hz; linarith)
  have hd' : ∀ x ∈ S, ∀ z ∈ Metric.ball z₀ (r / 4), HasDerivAt (fun z => Φ z x) (deriv (fun z => Φ z x) z) z := fun x hx z hz =>
    ((hd x hx).differentiableAt (hU.mem_nhds (sub (small z hz (Metric.mem_closedBall_self (by linarith)))))).hasDerivAt
  have m' : AEStronglyMeasurable (fun x => deriv (fun z => Φ z x) z₀) (μ.restrict S) := by
    let u : ℕ → ℂ := fun n => z₀ + ((r / 4 * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
    have u0 : Tendsto u atTop (𝓝[≠] z₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have : Tendsto (fun n : ℕ => r / 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (r / 4 * 0)) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
        have h2 := (Complex.continuous_ofReal.tendsto _).comp this
        simpa [u] using h2.const_add z₀
      · have : (0 : ℝ) < r / 4 * (1 / ((n : ℝ) + 1)) := by positivity
        simp only [u, mem_compl_iff, mem_singleton_iff, add_eq_left, ofReal_eq_zero]
        exact this.ne'
    have uU : ∀ n, u n ∈ U := fun n => by
      refine sub ?_
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [u, add_sub_cancel_left, norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
      nlinarith
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x => (u n - z₀)⁻¹ * (Φ (u n) x - Φ z₀ x))
      (fun n => (((meas _ (uU n)).sub (meas _ hz₀)).const_mul _)) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    have := (hasDerivAt_iff_tendsto_slope.1 (hd' x hx z₀ (Metric.mem_ball_self (by linarith)))).comp u0
    exact this.congr fun n => by simp [slope_def_field, div_eq_inv_mul]
  refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.restrict S) (F := Φ) (F' := fun z x => deriv (fun z => Φ z x) z)
    (bound := fun _ => C / (r / 4)) (ε := r / 4) (by linarith) ?_ ?_ m' ?_ (integrable_const _) ?_).2).differentiableAt.differentiableWithinAt
  · filter_upwards [hU.mem_nhds hz₀] with z hz using meas z hz
  · refine (integrable_const C).mono' (meas z₀ hz₀) ?_
    filter_upwards [ae_restrict_mem hS.measurableSet] with x hx
    exact hC (z₀, x) ⟨Metric.mem_closedBall_self (by linarith), hx⟩
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx z hz
    have s := small z hz
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ fun w hw => hC (w, x) ⟨s (Metric.sphere_subset_closedBall hw), hx⟩
    exact (((hd x hx).mono (s.trans sub)).diffContOnCl_ball Subset.rfl)
  · filter_upwards [ae_restrict_mem hS.measurableSet] with x hx z hz using hd' x hx z hz

end RealFlux
