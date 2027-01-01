import ChargeLimit.TraceField

/-! Smoothness of the cutoff and logarithmic determinant in general smooth parameters. -/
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

lemma Rooted.amplitude (h : Rooted Ψ a) (hc : IsCutoff c) :
    ContDiffAt ℝ ∞ (fun x => Fluctuation.amplitude c (Ψ x) 1) a := by
  obtain ⟨K⟩ := Force.collar hc
  let f (x : X) := Laplace.point (fill (Ψ x) (center (Ψ x)))
  have hf : ContDiffAt ℝ ∞ f a := contDiffAt_pi.mpr h
  have hg : ContDiff ℝ ∞ (Thermal.Model.cutoff (N:=N) K) :=
    contDiff_infty.mpr (fun n => Thermal.Model.cutoff_regular n K N)
  apply (hg.contDiffAt.comp _ hf).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => by
    simp only [f,Function.comp_apply,Thermal.Model.cutoff_value,Fluctuation.amplitude,mul_one]
    rfl

lemma det_family {M : X → Links E → ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun x => matrix (M x) i j) a) :
    ContDiffAt ℝ ∞ (fun x => determinant (M x)) a :=
  LogDet.det_smooth (M:=fun x => matrix (M x)) h

lemma Rooted.det (h : Rooted Ψ a) :
    ContDiffAt ℝ ∞ (fun x => determinant (energy (Ψ x))) a :=
  det_family (M:=fun x => energy (Ψ x)) h.matrix_smooth

lemma Rooted.loop (h : Rooted Ψ a) (hc : IsCutoff c) (he : Ψ a = 1) :
    ContDiffAt ℝ ∞ (fun x => gaugeLoop c (Ψ x)) a := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  have hr : linkSq chord (Ψ a) < T.radius := by rw [he]; exact zero T N
  exact ((h.det.log (positive_det T hr).ne').div_const 2).sub
    ((h.amplitude hc).log (support T hr).ne')

end ChargeLimit.Fluctuation
