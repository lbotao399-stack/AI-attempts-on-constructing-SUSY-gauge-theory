import ChargeLimit.GaussWilson

/-! One-step determinant formula for the actual unnormalized gauge density and the normalized signed cost. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

theorem gauge_loop (h : linkSq chord V < T.radius) :
    Tendsto (fun β : ℝ => β/4 * (Laplace.rate β c V - Optimum.minimum V)) atTop
      (𝓝 (gaugeLoop c V - gaugeLoop c (1:GaugeField N))) := by
  have ht := (first_order T h).div_const 4
  rw [relative T h,mul_div_cancel_left₀ _ (show (4:ℝ) ≠ 0 by norm_num)] at ht
  exact ht.congr' (Eventually.of_forall fun β => by ring)

theorem signed_loop (h : linkSq chord V < T.radius) (hp : 0 < pf V) :
    Tendsto (fun β : ℝ => β/4 * (Thermal.Vacuum.cost β c V - Optimum.minimum V)) atTop
      (𝓝 (signedLoop c V - signedLoop c (1:GaugeField N))) := by
  have ht := (signed T h hp).div_const 4
  rw [signed_relative T h hp,mul_div_cancel_left₀ _ (show (4:ℝ) ≠ 0 by norm_num)] at ht
  exact ht.congr' (Eventually.of_forall fun β => by ring)

theorem loops (hc : IsCutoff c) (N : ℕ+) :
    ∀ᶠ V : GaugeField N in 𝓝 1,
      0 < Asymptotic.Gaussian.determinant (energy V) ∧ 0 < amplitude c V 1 ∧ 0 < pf V ∧
      Tendsto (fun β : ℝ => β/4 * (Laplace.rate β c V - Optimum.minimum V)) atTop
        (𝓝 (gaugeLoop c V - gaugeLoop c (1:GaugeField N))) ∧
      Tendsto (fun β : ℝ => β/4 * (Thermal.Vacuum.cost β c V - Optimum.minimum V)) atTop
        (𝓝 (signedLoop c V - signedLoop c (1:GaugeField N))) := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  filter_upwards [near T N] with V h
  exact ⟨positive_det T h.1,support T h.1,h.2,gauge_loop T h.1,signed_loop T h.1 h.2⟩

end ChargeLimit.Fluctuation
