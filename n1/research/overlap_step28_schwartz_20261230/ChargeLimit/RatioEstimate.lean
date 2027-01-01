import ChargeLimit.RatioCommon

/-! Uniform finite-coupling error for the true Wilson one-loop expansion and its signed counterpart. -/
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

open Fluctuation (gaugeLoop signedLoop pf)
open Asymptotic (Window)

theorem estimate (hc : IsCutoff c) :
    ∃ δ r a b d : ℝ, 0 < δ ∧ 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧
    ∀ᶠ β : ℝ in atTop, ∀ {N : ℕ+} (V : GaugeField N), linkSq chord V < δ →
      0 < TreeHaar.density β c V ∧ 0 < Asymptotic.Gaussian.determinant (energy V) ∧
      (0 < pf V → 0 < Thermal.Signed.density β c V ∧ signedDeviation β c V = deviation β c V) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ r → Real.exp (b*(m N:ℝ)-d*β*ρ^2) ≤ 1/2 →
        |deviation β c V| ≤ a * (m N:ℝ) * ρ + 4 * Real.exp (b*(m N:ℝ)-d*β*ρ^2) := by
  obtain ⟨D⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control D
  obtain ⟨δ,r,a,b,d,hδ,hr,ha,hb,hd,h⟩ := common_error hc
  refine ⟨min T.radius δ,r,2*a,b,d,lt_min T.radius_pos hδ,hr,by positivity,hb,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with β hβ hpos
  intro N V hv
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hv
  refine ⟨Fluctuation.positive T h₁ _,Fluctuation.positive_det T h₁,
    fun hp => ⟨Fluctuation.density_pos T h₁ hp _,cancel T h₁ hp hpos⟩,?_⟩
  intro ρ hp hs ht
  obtain ⟨W,H⟩ := hβ N ρ hp hs ht
  rw [subtract T W h₁ hpos]
  refine (abs_sub _ _).trans ((add_le_add (H 1 ((cold N).trans_lt hδ)) (H V h₂)).trans ?_)
  exact le_of_eq (by ring)

end ChargeLimit.Saddle
