import ChargeLimit.GibbsTail

/-! One threshold for all lattice sizes, with a normalized Haar tail at its actual maximizer. -/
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

theorem concentration (hc : IsCutoff c) : ∃ ε t K : ℝ,
    0 < ε ∧ 0 < t ∧ 0 < K ∧ ∀ᶠ β in atTop, ∀ {N : ℕ+} (V : GaugeField N),
    linkSq chord V < ε →
    0 < TreeHaar.density β c V ∧
    |(Laplace.rate β c V - Optimum.profile β hc V) / (m N:ℝ)| ≤ 8*K/β ∧
    ∃ G : Links (Free N), weight β c V G = peak β hc V ∧
      Thermal.Model.average β c (fun U => distance U (fill V G)) V / (m N:ℝ) ≤
        (2*K/t) / β ∧
      ∀ s : ℝ, probability β c V G ((2*K + s)/(t*β) * (m N:ℝ)) ≤ Real.exp (-s*(m N:ℝ)) := by
  obtain ⟨ε,t,K,he,ht,hk,h⟩ := uniform hc
  refine ⟨ε,t,K,he,ht,hk,?_⟩
  filter_upwards [h] with β hβ
  obtain ⟨r,D⟩ := hβ
  intro N V hv
  obtain ⟨G,H⟩ := D.applies hv
  exact ⟨density_pos D H,per_link D hv,G,H.maximal,average_distance D H,large_deviation D H⟩

end ChargeLimit.Gibbs
