import ChargeLimit.FluctLog

/-! The first absolute correction to the integrated gauge cost at any fixed small total boundary. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Fluctuation

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Asymptotic (Phase gaussianMass dim)
open Chart.Coordinates (classical)
variable {L : Bounds c} (T : Control L)

def correction (c : SU2 → ℝ) (V : GaugeField N) :=
  4 * (Real.log (coefficient c (1:GaugeField N)) - Real.log (coefficient c V))

theorem first_order (h : linkSq chord V < T.radius) :
    Tendsto (fun β => β * (Laplace.rate β c V - Optimum.minimum V)) atTop
      (𝓝 (correction c V)) := by
  obtain ⟨D⟩ := Asymptotic.window (Free N)
  have hp := coefficient_pos T h
  have hz := coefficient_pos T (zero T N)
  have ht := (((asymptotic T D (zero T N)).log (mul_pos D.live hz).ne').sub
    ((asymptotic T D h).log (mul_pos D.live hp).ne')).const_mul 4
  rw [Real.log_mul D.live.ne' hz.ne',Real.log_mul D.live.ne' hp.ne',add_sub_add_left_eq_sub] at ht
  exact ht.congr' ((eventually_gt_atTop (0:ℝ)).mono fun β hb => (difference T h hb).symm)

theorem integrated (hc : IsCutoff c) : ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ+, ∃ J : ℝ, 0 < J ∧
    ∀ V : GaugeField N, linkSq chord V < ε →
    (∀ β : ℝ, 0 < TreeHaar.density β c V) ∧ 0 < coefficient c V ∧
    Tendsto (fun β : ℝ => (Real.sqrt β)^dim (Free N) *
      Real.exp (β * (Optimum.minimum V/4 - (Force.faces N).card)) * TreeHaar.density β c V)
      atTop (𝓝 (J * coefficient c V)) ∧
    Tendsto (fun β => β * (Laplace.rate β c V - Optimum.minimum V)) atTop
      (𝓝 (correction c V)) := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨S⟩ := Chart.Coordinates.control L
  refine ⟨S.radius,S.radius_pos,fun N => ?_⟩
  obtain ⟨D⟩ := Asymptotic.window (Free N)
  refine ⟨D.w 0,D.live,fun V h =>
    ⟨positive S h,coefficient_pos S h,?_,first_order S h⟩⟩
  exact (asymptotic S D h).congr' (Eventually.of_forall fun β => unscaled β hc V)

end ChargeLimit.Fluctuation
