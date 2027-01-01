import ChargeLimit.FitWindow

/-! The band error is sublogarithmic and the classical multiplier tends to one for every allowed amplitude family. -/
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

lemma readout_error_limit (B K : ℝ) (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0)) :
    Tendsto (fun y => readoutError B K (n y) (τ y) / Real.log (n y).val) l (𝓝 0) := by
  have he := ((tendsto_const_nhds (x:=B)).div_atTop (log_period hn)).add (ht.const_mul K)
  rw [mul_zero,add_zero] at he
  exact he.congr fun y => by rw [readoutError,amplitudeRatio,add_div,mul_div_assoc]

lemma Calibration.multiplier_limit (h : Calibration c C δ B K M) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0))
    (hz : ∀ᶠ y in l, τ y ≠ 0) :
    Tendsto (fun y => classicalRatio i j (n y) (τ y)) l (𝓝 1) := by
  have ha := amplitude_interval hd hn ht
  have hh := ((area_to_length hn ha).pow 2).const_mul M
  rw [zero_pow (by decide),mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hn.eventually (eventually_ge_atTop 4),ha,hz] with y hy hv hg
  rw [Real.norm_eq_abs]
  exact (h.ready hy hv hg i j e).1

lemma Calibration.observed_limit (h : Calibration c C δ B K M) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0))
    (hz : ∀ᶠ y in l, τ y ≠ 0)
    (hb : ∀ᶠ y in l, C * Real.log (n y).val ≤ b y) (p : Channel) :
    Tendsto (fun y => p.observed c i j (n y) (τ y) (b y) / Real.log (n y).val -
      b y / Real.log (n y).val * classicalRatio i j (n y) (τ y)) l (𝓝 p.slope) := by
  have hh := readout_error_limit B K hn ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [hn.eventually (eventually_ge_atTop 4),amplitude_interval hd hn ht,hz,hb,
    (log_period hn).eventually (eventually_gt_atTop 0)] with y hy ht h₀ hv hp
  rw [Real.norm_eq_abs,div_mul_eq_mul_div,← sub_div,div_sub' hp.ne',abs_div,
    abs_of_pos hp,sub_sub,mul_comm (Real.log _)]
  exact div_le_div_of_nonneg_right ((h.ready hy ht h₀ i j e).2.2 p |>.estimate _ hv) hp.le

end ChargeLimit.BoxLaw
