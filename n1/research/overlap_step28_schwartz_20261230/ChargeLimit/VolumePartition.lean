import ChargeLimit.VolumeLog

/-! Logarithmic entropy of a full compact fiber. The coefficient is independent of period and small boundary data. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

theorem entropy (hc : IsCutoff c) : ∃ ε K : ℝ, 0 < ε ∧ 0 < K ∧
    ∀ᶠ β in atTop, ∀ {N : ℕ+} (V : GaugeField N), linkSq chord V < ε →
    0 < TreeHaar.density β c V ∧ 0 < peak β hc V ∧
    |(Real.log (peak β hc V) - Real.log (TreeHaar.density β c V)) / (m N:ℝ) -
      3/2 * Real.log β| ≤ K := by
  obtain ⟨C,hC,h⟩ := Volume.thermal_scale
  obtain ⟨ε,t,K,he,_,hk,hd⟩ := uniform hc
  refine ⟨ε,K+C,he,add_pos_of_pos_of_nonneg hk hC,?_⟩
  filter_upwards [h,hd] with β hβ hr
  obtain ⟨r,D⟩ := hr
  intro N V hV
  obtain ⟨G,H⟩ := D.applies hV
  refine ⟨density_pos D H,H.pos,?_⟩
  have hm := m_pos N
  have hv := (abs_le.mp (hβ _ D.radius D.scale))
  have hl := mul_le_mul_of_nonneg_left hv.1 hm.le
  have hu := mul_le_mul_of_nonneg_left hv.2 hm.le
  have ht := abs_le.mp (log_estimate D H)
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hm]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hm]
    linarith

end ChargeLimit.Gibbs
