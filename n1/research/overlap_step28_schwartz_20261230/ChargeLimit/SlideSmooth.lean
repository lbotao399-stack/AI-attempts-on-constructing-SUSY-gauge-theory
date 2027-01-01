import ChargeLimit.SlidePath

/-! Entrywise C² paths suffice. The ordered product of the three paper arcs realizes every velocity in this class. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Model
open Tree (Tangent)
open Forest (optimum)
open Laplace (point Ambient)
open Haar (Edge)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {D : Tree.Links (N*2)}

def Smooth (P : ℝ → GaugeField N) :=
  ∀ e : Edge N, ContDiff ℝ 2 (fun t => (P t e).val)

lemma arc_smooth (a : Fin 3) (s : ℝ) :
    ContDiff ℝ 2 (fun t => (Tree.axis a s t).val) := by
  simp only [Tree.axis,Adapter.old,arc]
  have hf : ContDiff ℝ 2 (fun t : ℝ => (-1/2:ℝ) * (s*t)) := by fun_prop
  exact ((Complex.ofRealCLM.contDiff.comp hf.cos).smul contDiff_const).add
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hf.sin)).smul contDiff_const)

lemma chart_smooth (v : Tree.Vec) : ContDiff ℝ 2 (fun t => (Tree.chart v t).val) :=
  ((arc_smooth 0 (v 0)).mul (arc_smooth 1 (v 1))).mul (arc_smooth 2 (v 2))

theorem lifted (A : Tree.Links N) : Smooth (Tree.lift A) :=
  fun e => chart_smooth (vector A e)

lemma smooth_path (h : Smooth P) (A : Tree.Links N) : Smooth (path P A) := by
  intro e
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩ | ⟨p,rfl⟩ | ⟨p,rfl⟩
  · simp only [path,TreeHaar.branch_fill]
    exact contDiff_const
  · simp only [path,TreeHaar.last]
    exact h p
  simp only [path,TreeHaar.free]
  exact lifted (optimum N A) p.val

abbrev Fields (N : ℕ+) := Ambient (Edge (N*2))

def matrices (P : ℝ → GaugeField N) (A : Tree.Links N) (t : ℝ) : Fields N :=
  point (path P A t)

lemma smooth_matrices (h : Smooth P) (A : Tree.Links N) :
    ContDiff ℝ 2 (matrices P A) :=
  contDiff_pi.mpr (smooth_path h A)

end Model

end ChargeLimit.Thermal
