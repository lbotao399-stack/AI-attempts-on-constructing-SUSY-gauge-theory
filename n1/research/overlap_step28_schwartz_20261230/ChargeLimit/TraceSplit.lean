import ChargeLimit.TraceCollar
import ChargeLimit.TraceIntrinsic

/-! The exact coefficient of the tree Schur form in the cutoff correction. -/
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

def shell (P : ℝ → GaugeField N) := traceTerm (fun t => energy (P t)) / 4

def localShift (K : Force.Collar c) (A : Tree.Links N) := Tree.shift K * Tree.effective A / 8

theorem split_response (K : Force.Collar c) (h : SmoothPath P) (k : Tree.Tangent P A) :
    response c P = shell P + localShift K A := by
  obtain ⟨L⟩ := Chart.bounds K.valid
  obtain ⟨T⟩ := Chart.Coordinates.control L
  have hr := rooted_path K.valid h k
  have hp := (hr.amplitude K.valid).log (support T (in_range T k).self_of_nhds.1).ne'
  have hv := LogDet.value (hp.of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat)))))
    (cutoff_limit K k)
  rw [response,← hv,sub_neg_eq_add]
  rfl

theorem shell_response (K : Force.Collar c) (hP : Thermal.Model.Smooth P)
    (h : SmoothPath P) (k : Tree.Tangent P A) :
    SecondOrder c P A (shell P + localShift K A) :=
  (split_response K h k) ▸ formula K.valid hP h k

theorem shell_rays (K : Force.Collar c) (A : Tree.Links N) :
    SecondOrder c (Tree.lift A) A (shell (Tree.lift A) + localShift K A) :=
  shell_response K (Thermal.Model.lifted A) (lifted_path A) (Tree.lifted A)

end ChargeLimit.Fluctuation
