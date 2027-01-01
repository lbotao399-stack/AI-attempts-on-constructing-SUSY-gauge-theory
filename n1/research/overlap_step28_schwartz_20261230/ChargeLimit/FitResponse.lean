import ChargeLimit.FitScale
import ChargeLimit.FitExact

/-! The observed slope determines the bare slope and conversely, without assuming a limit of the derivative. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}
open Saddle.Matching (wilsonAt signedAt)
variable {r δ K D U V R a κ : ℝ}
variable {M E F : ℝ} {s : Bool}
variable {p : Channel}
variable {a₀ m d q z x : ℝ} {f : ℝ → ℝ}
variable {u : α → ℝ} {Q : ℝ}

theorem Calibration.inverse_limit (h : Calibration c C δ B K M) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0))
    (hz : ∀ᶠ y in l, τ y ≠ 0) (hb : ∀ᶠ y in l, C * Real.log (n y).val ≤ b y)
    (p : Channel) (Q : ℝ) :
    Tendsto (fun y => p.observed c i j (n y) (τ y) (b y) / Real.log (n y).val) l (𝓝 Q) ↔
      Tendsto (fun y => b y / Real.log (n y).val) l (𝓝 (Q - p.slope)) := by
  have hf := h.observed_limit hd e hn ht hz hb p
  have hg := h.multiplier_limit hd e hn ht hz
  constructor
  · intro hh
    have hk := (hh.sub hf).div hg one_ne_zero
    rw [div_one] at hk
    apply hk.congr'
    filter_upwards [hg.eventually (lt_mem_nhds zero_lt_one)] with y hy
    rw [Pi.div_apply,sub_sub_cancel,mul_div_cancel_right₀ _ (ne_of_gt hy)]
  intro hh
  have hk := hf.add (hh.mul hg)
  rw [mul_one,add_sub_cancel] at hk
  exact hk.congr fun y => sub_add_cancel _ _

lemma Calibration.threshold_limit (h : Calibration c C δ B K M) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0))
    (hz : ∀ᶠ y in l, τ y ≠ 0) (p : Channel) :
    Tendsto (fun y => p.threshold C B K i j (n y) (τ y) / Real.log (n y).val)
      l (𝓝 (C + p.slope)) := by
  have hf := readout_error_limit B K hn ht
  have hg := (((h.multiplier_limit hd e hn ht hz).const_mul C).add_const p.slope).add hf
  rw [mul_one,add_zero] at hg
  apply hg.congr'
  filter_upwards [(log_period hn).eventually (eventually_gt_atTop 0)] with y hy
  rw [Channel.threshold,add_div,add_div,mul_div_cancel_right₀ _ hy.ne',
    mul_right_comm C, mul_div_cancel_right₀ _ hy.ne']

end ChargeLimit.BoxLaw
