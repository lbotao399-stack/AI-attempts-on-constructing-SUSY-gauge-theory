import ChargeLimit.DirectLimit

/-! At logarithmic inverse coupling, the two physical secants have distinct limiting ratios to the exact Schur cost. -/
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

lemma log_band (hk : C ≤ κ) (hn : Tendsto (fun y => (n y).val) l atTop) :
    ∀ᶠ y in l, C * Real.log (n y).val ≤ κ * Real.log (n y).val :=
  ((log_period hn).eventually (eventually_ge_atTop 0)).mono fun _ hy =>
    mul_le_mul_of_nonneg_right hk hy

theorem DirectWindow.at_log (h : DirectWindow c C δ B K M) (hC : 0 < C) (hd : 0 < δ)
    (e : i ≠ j) (hk : C ≤ κ) (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0)) (p : Channel) :
    Tendsto (fun y => p.secant (κ * Real.log (n y).val) c i j (n y) (τ y) /
      schurCost i j (n y)) l (𝓝 (1 + p.slope / κ)) := by
  have hh := h.joint hC hd e hn (log_band hk hn) ht p
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hw := hh.norm
  rw [norm_zero] at hw
  apply hw.congr'
  filter_upwards [(log_period hn).eventually (eventually_gt_atTop 0)] with y hy
  rw [mul_div_mul_right _ _ hy.ne']

theorem DirectWindow.density_limit (h : DirectWindow c C δ B K M) (hC : 0 < C) (hd : 0 < δ)
    (e : i ≠ j) (hk : C ≤ κ) (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0))
    (hz : ∀ᶠ y in l, τ y ≠ 0) (p : Channel) :
    (∀ᶠ y in l, 0 < p.ratio (κ * Real.log (n y).val) c i j (n y) (τ y)) ∧
    Tendsto (fun y => -Real.log (p.ratio (κ * Real.log (n y).val) c i j (n y) (τ y)) /
      ((κ * Real.log (n y).val) * (τ y)^2) / schurCost i j (n y))
      l (𝓝 (1 + p.slope / κ)) := by
  have hg := (hn.eventually (eventually_ge_atTop 4)).and
    ((log_band hk hn).and ((amplitude_interval hd hn ht).and hz))
  refine ⟨hg.mono fun _ hy => (h.physical hy.1 hy.2.1 hy.2.2.1 e p hy.2.2.2).1,?_⟩
  refine (h.at_log hC hd e hk hn ht p).congr' ?_
  filter_upwards [hg] with y hy
  rw [(h.physical hy.1 hy.2.1 hy.2.2.1 e p hy.2.2.2).2]

end ChargeLimit.BoxLaw
