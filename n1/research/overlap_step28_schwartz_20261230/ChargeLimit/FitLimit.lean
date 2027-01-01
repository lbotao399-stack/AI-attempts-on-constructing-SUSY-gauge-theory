import ChargeLimit.FitResponse

/-! Exact fitting for every growing-volume target strictly above the threshold slope, with the limit for all choices of solutions. -/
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

theorem Calibration.fit_limit (h : Calibration c C δ B K M) (hd : 0 < δ) (e : i ≠ j)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (ht : Tendsto (fun y => amplitudeRatio (n y) (τ y)) l (𝓝 0))
    (hz : ∀ᶠ y in l, τ y ≠ 0) (p : Channel)
    (hu : Tendsto (fun y => u y / Real.log (n y).val) l (𝓝 Q))
    (hQ : C + p.slope < Q) :
    (∀ᶠ y in l, IsLeast (p.solutions c C i j (n y) (τ y) (u y))
      (p.fitted c C i j (n y) (τ y) (u y))) ∧
    Tendsto (fun y => p.fitted c C i j (n y) (τ y) (u y) / Real.log (n y).val)
      l (𝓝 (Q - p.slope)) ∧
    ∀ b : α → ℝ, (∀ᶠ y in l, b y ∈ p.solutions c C i j (n y) (τ y) (u y)) →
      Tendsto (fun y => b y / Real.log (n y).val) l (𝓝 (Q - p.slope)) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hQ
  have ha := h.threshold_limit hd e hn ht hz p
  have hh : ∀ᶠ y in l, p.threshold C B K i j (n y) (τ y) ≤ u y := by
    filter_upwards [ha.eventually (gt_mem_nhds hv),hu.eventually (lt_mem_nhds hv'),
      (log_period hn).eventually (eventually_gt_atTop 0)] with y h₁ h₂ h₃
    exact (div_le_div_iff_of_pos_right h₃).mp (h₁.trans h₂).le
  have hg := (hn.eventually (eventually_ge_atTop 4)).and
    ((amplitude_interval hd hn ht).and (hz.and hh))
  have hf := hg.mono fun y hy => (h.exact_fit hy.1 hy.2.1 hy.2.2.1 e p hy.2.2.2).1
  have main (b : α → ℝ) (hb : ∀ᶠ y in l, b y ∈ p.solutions c C i j (n y) (τ y) (u y)) :
      Tendsto (fun y => b y / Real.log (n y).val) l (𝓝 (Q - p.slope)) := by
    apply (h.inverse_limit hd e hn ht hz (b:=b) (hb.mono fun _ hx => hx.1) p Q).mp
    apply hu.congr'
    filter_upwards [hg,hb] with y hy hx
    rw [((h.exact_fit hy.1 hy.2.1 hy.2.2.1 e p hy.2.2.2).2.2 _ hx).2.2.1]
  exact ⟨hf,main _ (hf.mono fun _ hy => hy.1),main⟩

end ChargeLimit.BoxLaw
