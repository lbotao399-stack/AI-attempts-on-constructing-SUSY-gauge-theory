import ChargeLimit.JetMassless

/-! First corrections to the Schur coefficient for the Wilson and massless densities. -/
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

open Thermal (punctured)
open Thermal.Vacuum (secant curvature)

structure SecondOrder (c : SU2 → ℝ) (P : ℝ → GaugeField N) (A : Tree.Links N) (v : ℝ) : Prop where
  gauge : Tendsto (fun β => shift β c P A) atTop (𝓝 v)
  geometry : Tendsto (loopSecant c P) (𝓝[≠] 0) (𝓝 v)
  joint : Tendsto (fun p => rateShift p.1 c P p.2) punctured (𝓝 v)
  signed : Tendsto (fun β => signedShift β c P A) atTop (𝓝 (v - curvature (opposite N) P))
  determinant : Tendsto (signedSecant c P) (𝓝[≠] 0) (𝓝 (v - curvature (opposite N) P))
  total : Tendsto (fun p => signedRateShift p.1 c P p.2) punctured
    (𝓝 (v - curvature (opposite N) P))

theorem second_order (hc : IsCutoff c) (hP : Thermal.Model.Smooth P)
    (h : SmoothPath P) (k : Tree.Tangent P A) : ∃ v : ℝ, SecondOrder c P A v := by
  obtain ⟨v,hv,hg,hu⟩ := gauge_exchange hc hP h k
  have hs := Thermal.Vacuum.variation hc hP k
  refine ⟨v,hv,hg,hu,?_,?_,?_⟩
  · apply (hv.sub_const _).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb
    exact (signed_value hc hP k hb).symm
  · exact (hg.sub hs).congr fun t => (signed_secant c P t).symm
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  have hh := (in_range T k).filter_mono (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  apply (hu.sub (hs.comp tendsto_snd)).congr'
  filter_upwards [tendsto_fst.eventually (eventually_gt_atTop (0:ℝ)),tendsto_snd.eventually hh]
    with p hb ht
  exact (signed_rate T ht.1 ht.2 hb).symm

theorem rays (hc : IsCutoff c) (A : Tree.Links N) :
    ∃ v : ℝ, SecondOrder c (Tree.lift A) A v :=
  second_order hc (Thermal.Model.lifted A) (lifted_path A) (Tree.lifted A)

end ChargeLimit.Fluctuation
