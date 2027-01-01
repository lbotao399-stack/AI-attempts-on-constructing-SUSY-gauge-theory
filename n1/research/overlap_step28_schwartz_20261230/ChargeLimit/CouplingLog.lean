import ChargeLimit.CouplingUniform

/-! Uniform logarithmic remainder in the actual integrated signed marginal after subtracting the constrained classical minimum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.HardStep

open Screening (probe shape wilsonCost)
open Fluctuation (shift signedShift gaugeForm signedForm)
open Saddle.Matching (wilsonAt signedAt)
variable {i j : Fin 4} {β : ℝ} {N : ℕ+} {c : SU2 → ℝ} {A : Tree.Links N}
open ComplexLink (length_sq length_nonneg)
variable {t : ℝ}
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ} {R : ℝ}
open Saddle.Matching (balance_pos)
open Gibbs (m m_pos)
variable {P δ K W B : ℝ}

theorem estimates (hc : IsCutoff c) (e : i ≠ j) (hR : 0 < R) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ {N : ℕ+}, n₀ ≤ N.val → ∀ {β t : ℝ},
      Regime R W N β t →
        |measuredGauge β c i j N t| ≤ C ∧
        |measuredSigned β c i j N t - 2/(3*Real.pi^2) * Real.log N.val| ≤ C := by
  obtain ⟨P,hp,n₀,h⟩ := simultaneous hc hR W
  obtain ⟨D,hd,hd'⟩ := bounded hc
  obtain ⟨E,he,he'⟩ := signed_log hc e
  have hw : 0 < window R W := by unfold window; positivity
  refine ⟨P * window R W + D + E,by positivity,n₀,?_⟩
  intro N n β t hr
  obtain ⟨hn,_,hu,hf⟩ := h n hr
  obtain ⟨hg,hs⟩ := hf i j
  have ha := mul_le_mul_of_nonneg_left hu hp.le
  constructor
  · have hv := abs_sub_le (measuredGauge β c i j N t) (gauge c i j N) 0
    simp only [sub_zero] at hv
    linarith only [hv,hg,ha,hd' hn i j,he]
  · exact (abs_sub_le _ _ _).trans ((add_le_add (hs.trans ha) (he' hn)).trans
      (by linarith only [hd]))

theorem joint (hc : IsCutoff c) (e : i ≠ j) (hR : 0 < R) (hW : 0 ≤ W)
    (hn : Tendsto (fun y => (n y).val) l atTop)
    (hw : ∀ᶠ y in l, Regime R W (n y) (b y) (τ y)) :
    Tendsto (fun y => measuredGauge (b y) c i j (n y) (τ y) / Real.log (n y).val) l (𝓝 0) ∧
    Tendsto (fun y => measuredSigned (b y) c i j (n y) (τ y) / Real.log (n y).val)
      l (𝓝 (2/(3*Real.pi^2))) := by
  obtain ⟨C,_,n₀,h⟩ := estimates hc e hR hW
  have hr := (hn.eventually (eventually_ge_atTop n₀)).and hw
  constructor
  · apply slope (C:=C) hn
    filter_upwards [hr] with y hy
    simpa only [zero_mul,sub_zero] using (h hy.1 hy.2).1
  exact slope (C:=C) hn (hr.mono fun _ hy => (h hy.1 hy.2).2)

end ChargeLimit.HardStep
