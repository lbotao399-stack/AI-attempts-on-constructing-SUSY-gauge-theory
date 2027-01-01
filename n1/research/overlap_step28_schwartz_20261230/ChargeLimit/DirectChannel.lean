import ChargeLimit.FiniteLimit

/-! The conventional two-phase secant uses only the unmodified physical marginal and the cold reference. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (hessian)
open LocalResponse (Coarse steps cross spike lift)
open Fluctuation (gradient SiteColour perturb grad_tangent rateShift)
open Screening (probe shape mesh mesh_pos cosSite sinSite wilsonCost)
open GaugeWave (strand sep corr)
variable {N : ℕ+} {β C B W t : ℝ} {c : SU2 → ℝ} {i j : Fin 4}
  {P : ℝ → GaugeField N} {A : Tree.Links N} {x y cut : Lattice N}
open HardStep (measuredGauge measuredSigned paired mode schurCost coefficient)
variable {α : Type} {l : Filter α} {n : α → ℕ+} {b τ : α → ℝ}
open Saddle.Matching (wilsonAt signedAt)
variable {r δ K D U V R a κ : ℝ}
variable {M E F : ℝ} {s : Bool}

inductive Channel
  | gauge
  | signed

namespace Channel

def density : Channel → ℝ → (SU2 → ℝ) → GaugeField N → ℝ
  | gauge => TreeHaar.density
  | signed => Thermal.Signed.density

def rate : Channel → ℝ → (SU2 → ℝ) → GaugeField N → ℝ
  | gauge => Laplace.rate
  | signed => Thermal.Vacuum.cost

def curvature : Channel → ℝ → (SU2 → ℝ) → (ℝ → GaugeField N) → ℝ
  | gauge => Thermal.Model.coefficient
  | signed => Thermal.Vacuum.coefficient

def measured : Channel → ℝ → (SU2 → ℝ) → Fin 4 → Fin 4 → ℕ+ → ℝ → ℝ
  | gauge => measuredGauge
  | signed => measuredSigned

def slope : Channel → ℝ
  | gauge => 0
  | signed => 2/(3*Real.pi^2)

variable (p : Channel)

def secant (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) (t : ℝ) :=
  let X := Tree.lift (mode i j false N)
  let Y := Tree.lift (mode i j true N)
  if t = 0 then (p.curvature β c X + p.curvature β c Y) / 4
  else (p.rate β c (X t) + p.rate β c (Y t)) / (4*t^2)

lemma signed_zero (β : ℝ) (c : SU2 → ℝ) (i j : Fin 4) (N : ℕ+) :
    signed.secant β c i j N 0 = coefficient β c i j N := by
  rw [secant]
  simp only [if_true,curvature,HardStep.coefficient]

lemma rate_eq (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :
    p.rate β c V = (4/β) *
      (Real.log (p.density β c (1:GaugeField N)) - Real.log (p.density β c V)) := by
  cases p <;> rfl

lemma live (h : Live β c i j N t) (s : Bool) :
    0 < p.density β c (Tree.lift (mode i j s N) t) := by
  cases p
  · exact (h s).1
  exact (h s).2

lemma cold (h : Live β c i j N 0) : 0 < p.density β c (1:GaugeField N) := by
  have hv := p.live h false
  rwa [(Tree.lifted _).cold] at hv

end Channel

end ChargeLimit.BoxLaw
