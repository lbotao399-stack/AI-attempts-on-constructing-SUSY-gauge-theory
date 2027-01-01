import ChargeLimit.RatioScale
import ChargeLimit.RatioSubtract

/-! Simultaneous absolute log errors at every boundary and the vacuum, before subtracting the common factor. -/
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

theorem common_error (hc : IsCutoff c) :
    ∃ δ r a b d : ℝ, 0 < δ ∧ 0 < r ∧ 0 < a ∧ 0 < b ∧ 0 < d ∧
    ∀ᶠ β : ℝ in atTop, ∀ (N : ℕ+) (ρ : ℝ), 0 < ρ → ρ ≤ r →
      Real.exp (b*(m N:ℝ)-d*β*ρ^2) ≤ 1/2 → ∃ W : Window (Free N),
      ∀ V : GaugeField N, linkSq chord V < δ →
        |residual W β c V| ≤ a * (m N:ℝ) * ρ + 2 * Real.exp (b*(m N:ℝ)-d*β*ρ^2) := by
  obtain ⟨C,δ,hδ,h⟩ := models hc
  obtain ⟨G⟩ := geometry
  obtain ⟨ε,K,hε,hk,hh⟩ := doubling hc
  let r := min C.r (1/2/drift G C)
  refine ⟨min δ ε,r,expense G C,volumeCost G C K,damping G C,
    lt_min hδ hε,lt_min C.pos (div_pos (by norm_num) (drift_pos G C)),expense_pos G C,
    volume_pos G C hk,damping_pos G C,?_⟩
  filter_upwards [hh,eventually_gt_atTop (0:ℝ)] with β hβ hb
  intro N ρ hp hr ht
  obtain ⟨hs,hu⟩ := le_min_iff.mp hr
  obtain ⟨W,hW⟩ := windows G (Free N) hp (hs.trans C.small)
  have he : tail G C K (Free N) (Real.sqrt β) ρ =
      Real.exp (volumeCost G C K*(m N:ℝ) - damping G C*β*ρ^2) := by rw [tail,Real.sq_sqrt hb.le]
  refine ⟨W,?_⟩
  intro V hv
  obtain ⟨hx,hy⟩ := lt_min_iff.mp hv
  obtain ⟨Y⟩ := h V hx
  have H := comparison hW Y hk (Real.sqrt_pos.mpr hb) (hβ V hy) hp hs
    ((le_div_iff₀' (drift_pos G C)).mp hu) (he.trans_le ht)
  rw [scale_sqrt hc V hb,he] at H
  exact H

end ChargeLimit.Saddle
