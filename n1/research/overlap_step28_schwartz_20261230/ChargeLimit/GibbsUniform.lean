import ChargeLimit.GibbsEstimate

/-! All constants and the threshold in inverse coupling are chosen before the period. The cap radius is shared by all coarse inputs. -/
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

variable {hc : IsCutoff c} {t K ε : ℝ}

structure Common (β ε t K r : ℝ) (hc : IsCutoff c) : Prop where
  positive : 0 < β
  eps : 0 < ε
  slope : 0 < t
  cost : 0 < K
  radius : 0 < r
  scale : β*r^2 = 1
  peak_unit : ∀ N : ℕ+, peak β hc (1:GaugeField N) = wilsonWeight β c (1:GaugeField (N*2))
  applies : ∀ {N : ℕ+} {V : GaugeField N}, linkSq chord V < ε →
    ∃ G, Estimate β t K r hc V G

theorem uniform (hc : IsCutoff c) : ∃ ε t K : ℝ,
    0 < ε ∧ 0 < t ∧ 0 < K ∧ ∀ᶠ β in atTop, ∃ r, Common β ε t K r hc := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  obtain ⟨Z⟩ := Control.zone T
  obtain ⟨B⟩ := Force.collar hc
  let t := 1 / (4*T.constant) / 2
  have ht : 0 < t := by have := T.constant_pos; unfold t; positivity
  obtain ⟨C,hC,hu⟩ := upper ht
  have ha : 0 < Z.scale/4 := by have := Z.scale_pos; positivity
  have hk := add_pos_of_pos_of_nonneg ha (Real.log_nonneg hC)
  refine ⟨Z.radius,t,Z.scale/4+Real.log C,Z.radius_pos,ht,hk,?_⟩
  filter_upwards [Chart.Coordinates.large L B,Laplace.scales Z.pos] with β hb hr
  obtain ⟨hβ,r,hr,hr',hs⟩ := hr
  refine ⟨r,⟨hβ,Z.radius_pos,ht,hk,hr,hs,?_,?_⟩⟩
  · intro N
    have hm := (Optimum.maximize β hc (1:GaugeField N)).choose_spec
    rw [peak,← hm.value hc,← Optimum.reduced_weight hc,hm.initial B hb.1]
  intro N V hv
  obtain ⟨G,hG⟩ := pinned Z hb.1 hb.2 hv
  exact ⟨G,hG.estimate ha.le hβ hr hr' hs (hu _ _ hβ hr hs) hC⟩

lemma cold (N : ℕ+) : linkSq chord (1:GaugeField N) = 0 := by
  simp [linkSq,chord]

lemma Common.unit (D : Common β ε t K r hc) (N : ℕ+) :
    ∃ G, Estimate β t K r hc (1:GaugeField N) G := D.applies (by rw [cold]; exact D.eps)

end ChargeLimit.Gibbs
