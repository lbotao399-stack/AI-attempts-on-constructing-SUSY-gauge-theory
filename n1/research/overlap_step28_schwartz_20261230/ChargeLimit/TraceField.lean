import ChargeLimit.TraceSmooth

/-! The free Wilson Hessian along a smooth family of minimizing fields. -/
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

def Rooted (Ψ : X → GaugeField N) (a : X) :=
  ∀ e : Edge (N*2), ContDiffAt ℝ ∞ (fun x => (fill (Ψ x) (center (Ψ x)) e).val) a

def fieldCost (Ψ : X → GaugeField N) (p : X × LocalHaar.Space (Free N)) :=
  Asymptotic.cost (energy (Ψ p.1)) p.2

lemma Rooted.joint (h : Rooted Ψ a) : ContDiffAt ℝ ∞ (fieldCost Ψ) (a,0) := by
  let g (u : LocalHaar.Space (Free N)) := entry (LocalHaar.put u)
  have hg : ContDiff ℝ ∞ g := contDiff_pi.mpr fun i =>
    (Bounds.links_all ∞).comp (contDiff_apply ℝ _ i)
  let f (z : X × LocalHaar.Space (Free N)) := moved (Ψ z.1) (g z.2)
  have hf : ContDiffAt ℝ ∞ f (a,0) := by
    refine contDiffAt_pi.mpr fun e =>
      ((h e).comp (f:=Prod.fst) (a,(0:LocalHaar.Space (Free N))) contDiffAt_fst).mul ?_
    exact ((factor_smooth e).comp (hg.comp contDiff_snd)).contDiffAt
  have he : fieldCost Ψ = Thermal.Model.energy ∘ f := by
    funext p
    simp only [Function.comp_apply,f,g,moved_value,Thermal.Model.energy_value]
    rfl
  rw [he]
  exact (contDiff_infty.mpr (fun n => Thermal.Model.energy_regular n N)).contDiffAt.comp _ hf

lemma Rooted.matrix_smooth (h : Rooted Ψ a) (i j : Axis (Free N)) :
    ContDiffAt ℝ ∞ (fun x => matrix (energy (Ψ x)) i j) a := by
  simp_rw [Asymptotic.Gaussian.entries]
  exact LogDet.entry_smooth h.joint (basis _ i) (basis _ j)

end ChargeLimit.Fluctuation
