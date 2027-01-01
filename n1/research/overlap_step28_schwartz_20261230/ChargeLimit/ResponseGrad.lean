import ChargeLimit.ResponseVelocity

/-! An exact pure gauge displacement of the external velocity in every colour. -/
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

abbrev SiteColour (N : ℕ+) := Fin 3 → Whitney.Scalar N

def gradient (w : SiteColour N) : Tree.Links N := fun a => Whitney.grad (w a)

def rotation (w : SiteColour N) (t : ℝ) (x : Lattice N) :=
  (Tree.chart (fun a => w a x) t)⁻¹

def perturb (P : ℝ → GaugeField N) (w : SiteColour N) (t : ℝ) :=
  gaugeTransform (rotation w t) (P t)

theorem grad_tangent (k : Tree.Tangent P A) (w : SiteColour N) :
    Tree.Tangent (perturb P w) (A + gradient w) := by
  intro x d
  have ha := Tree.reverse (Tree.realize (fun a => w a x))
  have hb := Tree.reverse (Tree.reverse (Tree.realize (fun a => w a (x+unitStep d))))
  have hm := Tree.combine (Tree.combine ha (k x d)) hb
  have he : (-(fun a => w a x) + (fun a => A a d x)) +
      -(-(fun a => w a (x+unitStep d))) = fun a => (A+gradient w) a d x := by
    funext a
    simp only [Pi.neg_apply,Pi.add_apply,gradient,Whitney.grad,Whitney.diff]
    ring
  rw [he] at hm
  exact hm

end ChargeLimit.Fluctuation
