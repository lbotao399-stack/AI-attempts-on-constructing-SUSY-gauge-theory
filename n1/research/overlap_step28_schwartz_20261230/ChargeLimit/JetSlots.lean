import ChargeLimit.JetLogExchange

/-! Left translation by the minimizing field changes exactly the independent free edges. -/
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

def factor (M : Env (Free N)) (e : Edge (N*2)) : Tree.Mat :=
  if he : e ∉ range (TreeHaar.reserved N) then M ⟨e,he⟩ else 1

lemma factor_smooth (e : Edge (N*2)) :
    ContDiff ℝ ∞ (fun M : Env (Free N) => factor M e) := by
  unfold factor
  by_cases h : e ∉ range (TreeHaar.reserved N)
  · simp only [dif_pos h]
    exact contDiff_apply ℝ _ _
  simp only [dif_neg h]
  exact contDiff_const

def moved (V : GaugeField N) (M : Env (Free N)) : Fields N :=
  fun e => (fill V (center V) e).val * factor M e

lemma moved_value (V : GaugeField N) (x : Links (Free N)) :
    moved V (entry x) = Laplace.point (fill V (center V * x)) := by
  funext e
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · have h : TreeHaar.branch N p ∈ range (TreeHaar.reserved N) := ⟨Sum.inl p,rfl⟩
    simp only [moved,Laplace.point,TreeHaar.branch_fill,factor,dif_neg (not_not.mpr h),mul_one]
  · have h : Haar.straight N p ∈ range (TreeHaar.reserved N) := ⟨Sum.inr p,rfl⟩
    simp only [moved,Laplace.point,TreeHaar.last,factor,dif_neg (not_not.mpr h),mul_one]
  have hp : TreeHaar.slot N p ∉ range (TreeHaar.reserved N) := p.property
  simp only [moved,Laplace.point,TreeHaar.free,factor,dif_pos hp]
  rfl

end ChargeLimit.Fluctuation
