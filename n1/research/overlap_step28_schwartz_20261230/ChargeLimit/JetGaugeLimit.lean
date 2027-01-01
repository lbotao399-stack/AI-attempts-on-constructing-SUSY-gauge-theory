import ChargeLimit.JetCentered
import ChargeLimit.JetCorrection

/-! The differentiated Laplace correction for the actual conditional Wilson integral. -/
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

open scoped ContDiff
open Chart.Coordinates (data)
open LocalHaar (Env entry)
open Thermal.Model (Fields)
open ThermalJet (Regular Moving Expansion changeLog)
variable {P : ℝ → GaugeField N} {A : Tree.Links N}

lemma fixed_shift (hc : IsCutoff c) (hP : Thermal.Model.Smooth P) (k : Tree.Tangent P A)
    (hb : 0 < β) : Tendsto (rateShift β c P) (𝓝[≠] 0) (𝓝 (shift β c P A)) := by
  have hh := (Thermal.Model.fixed_temperature hc hP k hb).sub (Optimum.minimum_limit k)
  apply (hh.const_mul (β/4)).congr
  intro t
  rw [rateShift]
  ring

theorem gauge_exchange (hc : IsCutoff c) (hP : Thermal.Model.Smooth P)
    (h : SmoothPath P) (k : Tree.Tangent P A) :
    ∃ v : ℝ, Tendsto (fun β => shift β c P A) atTop (𝓝 v) ∧
      Tendsto (loopSecant c P) (𝓝[≠] 0) (𝓝 v) ∧
      Tendsto (fun p => rateShift p.1 c P p.2) Thermal.punctured (𝓝 v) := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  obtain ⟨D⟩ := Asymptotic.window (Free N)
  have hh := in_range T k
  have hp := hh.filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have hz := hh.mono fun _ hv => asymptotic T D hv.1
  have hr : ∀ᶠ β : ℝ in atTop,
      Tendsto (changeLog (fun t => scaled β c (P t))) (𝓝[≠] 0) (𝓝 (shift β c P A)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    exact (fixed_shift hc hP k hb).congr' (hp.mono fun _ he => (convert_rate T k he.1 hb).symm)
  obtain ⟨v,hv,hg,hu⟩ := (scaled_expansion T h k).logs hz
    (mul_pos D.live (coefficient_pos T hh.self_of_nhds.1))
    (hh.mono fun _ ht _ hb => scaled_pos T ht.1 hb) hr
  refine ⟨v,hv,hg.congr' (hp.mono fun _ ht => convert_loop T D k ht.1),hu.congr' ?_⟩
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ)),tendsto_snd.eventually hp]
    with p hb ht
  exact convert_rate T k ht.1 hb

end ChargeLimit.Fluctuation
