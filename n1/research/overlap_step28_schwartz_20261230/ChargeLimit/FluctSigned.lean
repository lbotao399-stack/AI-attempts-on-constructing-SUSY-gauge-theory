import ChargeLimit.FluctGluino

/-! First correction to the actual coarse marginal in positive mass orientation, retaining the exact zero-mass Pfaffian. -/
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

open Thermal

lemma signed_split (h : linkSq chord V < T.radius) (hp : 0 < pf V) (hb : 0 < β) :
    β * (Vacuum.cost β c V - Optimum.minimum V) =
      β * (Laplace.rate β c V - Optimum.minimum V) +
        4 * (Real.log (pf (1:GaugeField N)) - Real.log (pf V)) := by
  have hz := pf_one N
  unfold pf at hp hz ⊢
  rw [Vacuum.cost,Signed.density,Signed.density,Laplace.rate,
    Real.log_mul (positive T (zero T N) β).ne' hz.ne',Real.log_mul (positive T h β).ne' hp.ne']
  field_simp
  ring

lemma separation (h : linkSq chord V < T.radius) (hp : 0 < pf V) :
    signedCorrection c V = correction c V +
      4 * (Real.log (pf (1:GaugeField N)) - Real.log (pf V)) := by
  rw [signedCorrection,correction,marked,marked,
    Real.log_mul (coefficient_pos T (zero T N)).ne' (pf_one N).ne',
    Real.log_mul (coefficient_pos T h).ne' hp.ne']
  ring

theorem signed (h : linkSq chord V < T.radius) (hp : 0 < pf V) :
    Tendsto (fun β => β * (Vacuum.cost β c V - Optimum.minimum V)) atTop
      (𝓝 (signedCorrection c V)) := by
  rw [separation T h hp]
  exact ((first_order T h).add_const _).congr'
    ((eventually_gt_atTop (0:ℝ)).mono fun β hb => (signed_split T h hp hb).symm)

theorem massless (hc : IsCutoff c) (N : ℕ+) :
    ∀ᶠ V : GaugeField N in 𝓝 1, (∀ β : ℝ, 0 < Signed.density β c V) ∧ 0 < marked c V ∧
      Tendsto (fun β => β * (Vacuum.cost β c V - Optimum.minimum V))
        atTop (𝓝 (signedCorrection c V)) := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  filter_upwards [near T N] with V h
  exact ⟨density_pos T h.1 h.2,mul_pos (coefficient_pos T h.1) h.2,signed T h.1 h.2⟩

end ChargeLimit.Fluctuation
