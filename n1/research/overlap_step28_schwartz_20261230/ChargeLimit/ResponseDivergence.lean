import ChargeLimit.ResponseGrad

/-! Point-source representation of the full colour gradient on a periodic lattice. -/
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

open Chart (hessian diag line)
open Thermal.Vacuum (logPf)
open Chart.Coordinates (parametrize ambient)

open Tree (pulse needle)

def spike (x : Lattice N) (a : Fin 3) : SiteColour N :=
  fun b y => if b = a ∧ y = x then 1 else 0

lemma stencil (x : Lattice N) (a : Fin 3) :
    gradient (spike x a) = ∑ i : Fin 4, (pulse (x-unitStep i,i) a - pulse (x,i) a) := by
  funext b d y
  simp only [Finset.sum_apply,Pi.sub_apply]
  rw [Finset.sum_eq_single d]
  · by_cases hb : b = a
    · simp [gradient,Whitney.grad,Whitney.diff,spike,pulse,needle,hb,eq_sub_iff_add_eq]
    simp [gradient,Whitney.grad,Whitney.diff,spike,pulse,hb]
  · intro i _ hi
    by_cases hb : b = a <;> simp [pulse,needle,hb,Ne.symm hi]
  simp

def divergence (F : Tree.Links N →L[ℝ] Tree.Links N →L[ℝ] ℝ)
    (A : Tree.Links N) (x : Lattice N) (a : Fin 3) :=
  ∑ i : Fin 4, (F A (pulse (x-unitStep i,i) a) - F A (pulse (x,i) a))

lemma divergence_eq (F : Tree.Links N →L[ℝ] Tree.Links N →L[ℝ] ℝ)
    (A : Tree.Links N) (x : Lattice N) (a : Fin 3) :
    divergence F A x a = F A (gradient (spike x a)) := by
  simp only [stencil,map_sum,map_sub,divergence]

end ChargeLimit.Fluctuation
