import ChargeLimit.JetCenter

/-! Ambient representatives for the original cutoff and centered Wilson energy. -/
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

def rise (P : ℝ → GaugeField N) (y : ℝ × Links (Free N)) :=
  energy (P y.1) y.2 - energy (P y.1) 1

def front (c : SU2 → ℝ) (P : ℝ → GaugeField N) (y : ℝ × Links (Free N)) :=
  amplitude c (P y.1) y.2

include T in
lemma rise_regular (h : SmoothPath P) (k : Tree.Tangent P A) : Regular (rise P) := by
  let f (y : ℝ × Env (Free N)) := Thermal.Model.energy (moved (P y.1) y.2)
  have hf (M) : ContDiffAt ℝ ∞ f (0,M) :=
    (contDiff_infty.mpr (fun n => Thermal.Model.energy_regular n N)).contDiffAt.comp _
      (moved_smooth T h k M)
  refine ⟨fun y => f y - f (y.1,entry 1),fun x => (hf _).sub ?_,?_⟩
  · exact (hf (entry 1)).comp (f:=fun y : ℝ × Env (Free N) => (y.1,entry 1)) ((0:ℝ),entry x)
      (contDiffAt_fst.prodMk contDiffAt_const)
  funext y
  simp only [f,moved_value,Thermal.Model.energy_value]
  rfl

include T in
lemma front_regular (h : SmoothPath P) (k : Tree.Tangent P A) : Regular (front c P) := by
  obtain ⟨K⟩ := Force.collar L.valid
  refine ⟨fun y => Thermal.Model.cutoff K (moved (P y.1) y.2),fun x => ?_,?_⟩
  · exact (contDiff_infty.mpr (fun n => Thermal.Model.cutoff_regular n K N)).contDiffAt.comp _
      (moved_smooth T h k _)
  funext y
  simp only [moved_value,Thermal.Model.cutoff_value]
  rfl

end ChargeLimit.Fluctuation
