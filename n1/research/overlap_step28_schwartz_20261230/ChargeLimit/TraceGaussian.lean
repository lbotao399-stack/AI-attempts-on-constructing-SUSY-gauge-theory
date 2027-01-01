import ChargeLimit.TraceValue
import ChargeLimit.TraceField

/-! The second trace at the canonical free link and colour axes. -/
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

def traceTerm (M : ℝ → Links E → ℝ) :=
  LogDet.secondTrace (fun t => matrix (M t)) 0

lemma trace_identity {M : ℝ → Links E → ℝ}
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun t => matrix (M t) i j) 0)
    (hn : 0 < determinant (M 0)) :
    iteratedDeriv 2 (fun t => Real.log (determinant (M t))) 0 = traceTerm M :=
  LogDet.jacobi (H:=fun t => matrix (M t))
    (fun i j => (h i j).of_le (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat))))) hn.ne'

def response (c : SU2 → ℝ) (P : ℝ → GaugeField N) :=
  traceTerm (fun t => energy (P t)) / 4 -
  iteratedDeriv 2 (fun t => Real.log (amplitude c (P t) 1)) 0 / 2

lemma rooted_path (hc : IsCutoff c) (h : SmoothPath P) (k : Tree.Tangent P A) :
    Rooted P 0 := by
  obtain ⟨L⟩ := Chart.bounds hc
  obtain ⟨T⟩ := Chart.Coordinates.control L
  exact center_smooth T h k

end ChargeLimit.Fluctuation
