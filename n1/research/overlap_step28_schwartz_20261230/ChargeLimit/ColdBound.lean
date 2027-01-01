import ChargeLimit.ColdProfile

/-! A uniform error estimate for the integrated cost relative to the global classical minimum. -/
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

open Chart.Coordinates (large)
open Chart.Coordinates.Control (Zone)
open Chart.Coordinates.Control.Zone (charge charge_pos)

lemma m_one (N : ℕ+) : 1 ≤ (m N:ℝ) := by
  have h := m_pos N
  exact_mod_cast (Nat.succ_le_of_lt (show 0 < m N by exact_mod_cast h))

theorem classical_bound (hc : IsCutoff c) : ∃ ε K : ℝ,
    0 < ε ∧ 0 < K ∧ ∀ᶠ β in atTop, ∀ {N : ℕ+} (V : GaugeField N),
    linkSq chord V < ε →
    0 < TreeHaar.density β c V ∧
    |Laplace.rate β c V - Optimum.minimum V| ≤ K * (m N:ℝ) / β := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  obtain ⟨Z⟩ := Control.zone T
  obtain ⟨B⟩ := Force.collar hc
  obtain ⟨ε,t,K,he,ht,hk,h⟩ := uniform hc
  let C := charge (T:=T)
  have hp : 0 < C := charge_pos
  refine ⟨min ε Z.radius,8*K + C*ε,lt_min he Z.radius_pos,by positivity,?_⟩
  filter_upwards [large L B,h] with β hβ hd
  obtain ⟨r,D⟩ := hd
  intro N V hv
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hv
  obtain ⟨G,H⟩ := D.applies h1
  refine ⟨density_pos D H,(abs_sub_le _ (Optimum.profile β hc V) _).trans ?_⟩
  have ha := Z.profile_change hβ.1 hβ.2 h2
  refine (add_le_add (rate_bound D h1) ha).trans ?_
  rw [← add_div,add_mul]
  have hh := h1.le.trans (le_mul_of_one_le_right he.le (m_one N))
  rw [mul_assoc C]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh hp.le)) D.positive.le

end ChargeLimit.Gibbs
