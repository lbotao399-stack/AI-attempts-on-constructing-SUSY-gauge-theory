import ChargeLimit.TraceGaussian
import ChargeLimit.TraceAmplitude

/-! Explicit second variation of the translated Wilson loop correction. -/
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

open Asymptotic.Gaussian (matrix determinant Axis basis)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Ψ : X → GaugeField N} {a : X}

lemma loop_value (hc : IsCutoff c) (h : Rooted P 0) (he : P 0 = 1) {v : ℝ}
    (hv : Tendsto (loopSecant c P) (𝓝[≠] 0) (𝓝 v)) :
    v = iteratedDeriv 2 (fun t => gaugeLoop c (P t)) 0 / 2 := by
  refine LogDet.value ((h.loop hc he).of_le
    (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))) ?_
  apply hv.congr
  intro t
  rw [ThermalJet.quotient,he,loopSecant]

lemma loop_explicit (hc : IsCutoff c) (h : Rooted P 0) (he : P 0 = 1) :
    iteratedDeriv 2 (fun t => gaugeLoop c (P t)) 0 / 2 = response c P := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  have hr : linkSq chord (P 0) < T.radius := by rw [he]; exact zero T N
  have hn := positive_det T hr
  have h2 := WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat)))
  have hd : ContDiffAt ℝ 2 (fun t => Real.log (determinant (energy (P t)))) 0 :=
    (h.det.log hn.ne').of_le h2
  have hg : ContDiffAt ℝ 2 (fun t => Real.log (amplitude c (P t) 1)) 0 :=
    ((h.amplitude hc).log (support T hr).ne').of_le h2
  unfold gaugeLoop response
  rw [LogDet.two hd hg,trace_identity (M:=fun t => energy (P t)) h.matrix_smooth hn]
  ring

theorem formula (hc : IsCutoff c) (hP : Thermal.Model.Smooth P)
    (h : SmoothPath P) (k : Tree.Tangent P A) : SecondOrder c P A (response c P) := by
  obtain ⟨v,hv⟩ := second_order hc hP h k
  have hr := rooted_path hc h k
  rwa [← loop_explicit hc hr k.cold,← loop_value hc hr k.cold hv.geometry]

theorem explicit_rays (hc : IsCutoff c) (A : Tree.Links N) :
    SecondOrder c (Tree.lift A) A (response c (Tree.lift A)) :=
  formula hc (Thermal.Model.lifted A) (lifted_path A) (Tree.lifted A)

end ChargeLimit.Fluctuation
