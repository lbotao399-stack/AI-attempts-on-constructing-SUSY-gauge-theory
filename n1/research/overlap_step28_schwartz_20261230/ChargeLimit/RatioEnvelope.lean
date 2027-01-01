import ChargeLimit.RatioVacuum

/-! After removing the classical minimum and dimension power, every log mass is within O(m) of one beta-independent reference. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control classical data)
open Forest (linkSq)
open Fluctuation (energy amplitude center)
variable {V : GaugeField N} {D : Bounds c} (T : Control D)

open Gibbs (m peak m_pos cold)
open Fluctuation (scaled)

theorem vacuum_bound (hc : IsCutoff c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop, ∀ N : ℕ+,
      |Real.log (scaled β c (1:GaugeField N)) - reference c N| ≤ K * (m N:ℝ) := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control D
  obtain ⟨δ,K,hδ,hk,h⟩ := Gibbs.entropy hc
  obtain ⟨_,_,_,_,_,_,hu⟩ := Gibbs.uniform hc
  refine ⟨K,hk,?_⟩
  filter_upwards [h,hu] with β hβ hv
  obtain ⟨r,R⟩ := hv
  intro N
  have he := (hβ (1:GaugeField N) ((cold N).trans_lt hδ)).2.2
  rw [vacuum_entropy T N R.positive (R.peak_unit N),abs_mul,abs_neg,
    abs_of_pos (m_pos N),mul_comm K]
  exact mul_le_mul_of_nonneg_left he (m_pos N).le

lemma scaled_pos (hv : linkSq chord V < T.radius) (hb : 0 < β) :
    0 < scaled β c V := by
  rw [Fluctuation.unscaled β D.valid]
  exact mul_pos (mul_pos (pow_pos (Real.sqrt_pos.mpr hb) _) (Real.exp_pos _))
    (Fluctuation.positive T hv _)

lemma oscillation (hv : linkSq chord V < T.radius) (hb : 0 < β)
    (h : |Laplace.rate β c V - Optimum.minimum V| ≤ K * (m N:ℝ) / β) :
    |Real.log (scaled β c V) - Real.log (scaled β c (1:GaugeField N))| ≤
      K/4 * (m N:ℝ) := by
  have he := congrArg abs (Fluctuation.difference T hv hb)
  rw [abs_mul,abs_of_pos hb,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at he
  rw [abs_sub_comm]
  linarith only [he,(le_div_iff₀' hb).mp h]

theorem scaled_bound (hc : IsCutoff c) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ+} (V : GaugeField N),
      linkSq chord V < δ → 0 < scaled β c V ∧
      |Real.log (scaled β c V) - reference c N| ≤ K * (m N:ℝ) := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control D
  obtain ⟨B,hB,h⟩ := vacuum_bound hc
  obtain ⟨δ,K,hδ,hk,hc'⟩ := Gibbs.classical_bound hc
  refine ⟨min T.radius δ,K/4+B,lt_min T.radius_pos hδ,by positivity,?_⟩
  filter_upwards [h,hc',eventually_gt_atTop (0:ℝ)] with β hβ he hb
  intro N V hv
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hv
  refine ⟨scaled_pos T h₁ hb,(abs_sub_le _ (Real.log (scaled β c (1:GaugeField N))) _).trans ?_⟩
  rw [add_mul]
  exact add_le_add (oscillation T h₁ hb (he V h₂).2) (hβ N)

end ChargeLimit.Saddle
