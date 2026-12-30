import Recon.Stmt.Family

/-! # Small facts for the nodes about the limits of a `Model`

Limits are taken along the ultrafilter `ω = hyperfilter ℕ`, which is finer than `atTop`. Every sequence in a compact interval has a limit along `ω`, so no
subsequence has to be chosen. -/

noncomputable section
open MeasureTheory Filter Set Topology
open LatticeDag.Energy

namespace Recon.FamLim

variable {X : Model} {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}

abbrev ω : Filter ℕ := (hyperfilter ℕ : Filter ℕ)

theorem lt (g : X.Good) : X.lo < X.hi := by linarith [g.C₁, g.lt]

theorem mem_ball (g : X.Good) {x : ℝ} (h : |x| ≤ X.R / 8) : (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := by
  have := g.R
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  linarith

theorem abs_le (g : X.Good) {x : ℝ} (h : x ∈ Icc X.lo X.hi) : |x| ≤ X.R / 8 :=
  _root_.abs_le.2 ⟨by linarith [g.R, g.lo, h.1], h.2.trans g.hi⟩

theorem mem (g : X.Good) {x : ℝ} (h : x ∈ Icc X.lo X.hi) : (x : ℂ) ∈ Metric.ball (0 : ℂ) X.R := mem_ball g (abs_le g h)

/-- A sequence in a compact interval has a limit along `ω`. -/
theorem limit {a b : ℝ} (s : ℕ → ℝ) (h : ∀ j, s j ∈ Icc a b) : ∃ y ∈ Icc a b, Tendsto s ω (𝓝 y) :=
  isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map s) (Eventually.of_forall h : ∀ᶠ j in ω, s j ∈ Icc a b)

/-- Locally uniform convergence at moving points. -/
theorem moving {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {R : ℝ} (h : TendstoLocallyUniformlyOn F f atTop (Metric.ball 0 R))
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) {s : ℕ → ℝ} {y : ℝ} (hy : (y : ℂ) ∈ Metric.ball (0 : ℂ) R) (hs : Tendsto s ω (𝓝 y)) :
    Tendsto (fun j => F j (s j)) ω (𝓝 (f y)) := by
  have h' : TendstoLocallyUniformlyOn F f ω (Metric.ball 0 R) := fun u hu x hx =>
    let ⟨t, ht, e⟩ := h u hu x hx
    ⟨t, ht, e.filter_mono Nat.hyperfilter_le_atTop⟩
  have t : Tendsto (fun j => (s j : ℂ)) ω (𝓝 (y : ℂ)) := (Complex.continuous_ofReal.tendsto y).comp hs
  refine h'.tendsto_comp (hf.continuousOn _ hy) hy (tendsto_nhdsWithin_iff.2 ⟨t, t.eventually (Metric.isOpen_ball.mem_nhds hy)⟩)

/-- The real part of a holomorphic function along the real axis. -/
theorem deriv_re {f : ℂ → ℂ} {R : ℝ} (h : DifferentiableOn ℂ f (Metric.ball 0 R)) {x : ℝ} (hx : (x : ℂ) ∈ Metric.ball (0 : ℂ) R) :
    HasDerivAt (fun y : ℝ => (f y).re) (deriv f x).re x :=
  (h.differentiableAt (Metric.isOpen_ball.mem_nhds hx)).hasDerivAt.real_of_complex

/-- The slope of the coupling is bounded below on the interval. -/
theorem rate_le (g : X.Good) {a : ℝ} (h : ∀ i N, ∀ x ∈ Icc X.lo X.hi, ∀ y ∈ Icc X.lo X.hi, x ≤ y → a * (y - x) ≤ (X.b i N y).re - (X.b i N x).re)
    (i N : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi) : a ≤ (deriv (X.b i N) x).re := by
  obtain ⟨C, hC⟩ := g.coupling
  have hd := (deriv_re (hC i N).1 (mem g hx)).hasDerivWithinAt (s := Icc X.lo X.hi)
  have nb : (𝓝[Icc X.lo X.hi \ {x}] x).NeBot := by
    have := (isPreconnected_Icc.preperfect_of_nontrivial ⟨X.lo, left_mem_Icc.2 (lt g).le, X.hi, right_mem_Icc.2 (lt g).le, (lt g).ne⟩) x hx
    rwa [AccPt, ← nhdsWithin_inter', inter_comm, ← diff_eq] at this
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 hd) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hy.2 with l | l
  · rw [← neg_div_neg_eq, neg_sub, neg_sub, le_div_iff₀ (sub_pos.2 l)]
    exact h i N y hy.1 x hx l.le
  · rw [le_div_iff₀ (sub_pos.2 l)]
    exact h i N x hx y hy.1 l.le

end Recon.FamLim
