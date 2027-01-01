import ChargeLimit.ShellDecay

/-! Free-link translation over an arbitrary fine background, before minimization. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FreeHessian

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Chart (Bounds)
open Chart.Coordinates (Control weighted)
open Forest (linkSq)
variable {V : GaugeField N} {F G : Links (Free N)}

open Chart (Field Index Near mask unit hessian action diag line block massRow farRow far)
open Asymptotic.Gaussian (Axis basis matrix determinant)
open Fluctuation (energy center)
open LocalHaar (put)

variable {i j : I N} (L : Bounds c)

open Chart (Box sq link field slot)
open Force (Face faces visits)
open scoped ContDiff
variable {X Y Z : Chart.Field N} {p : Face N} {u v : U N} {t : ℝ}

def shifted (X : Chart.Field N) (x : Links (Free N)) :=
  Force.action (Chart.field X * fill (1:GaugeField N) x)

def panel (X : Chart.Field N) := matrix (shifted X)

def potential (X : Chart.Field N) := Real.log (Asymptotic.Gaussian.determinant (shifted X))

lemma full_field (V : GaugeField N) (x : Links (Free N)) :
    fill V (center V) * fill (1:GaugeField N) x = fill V (center V * x) := by
  funext e
  rcases TreeHaar.cases_edge e with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩
  · simp [TreeHaar.branch_fill]
  · simp [TreeHaar.last]
  simp [TreeHaar.free]

lemma shift_eq (h : Chart.field X = fill V (center V)) : shifted X = energy V := by
  funext x
  rw [shifted,h,full_field]
  rfl

lemma at_zero (N : ℕ+) : shifted (0:Chart.Field N) = energy (1:GaugeField N) :=
  shift_eq (by rw [Chart.field_zero,Fluctuation.unit])

@[simp] lemma panel_zero (N : ℕ+) : panel (0:Chart.Field N) = H N := by
  rw [panel,at_zero]
  rfl

def localEnergy (z : Box × Box) :=
  Force.energy ((link (z.1 0)*link (z.2 0) * (link (z.1 1)*link (z.2 1))) *
    (link (z.1 2)*link (z.2 2) * (link (z.1 3)*link (z.2 3)))⁻¹)

lemma decompose (X : Chart.Field N) (u : U N) :
    Asymptotic.cost (shifted X) u =
      ∑ p ∈ faces N, localEnergy (Chart.read p X,Chart.read p (extend N u)) := by
  rw [Asymptotic.cost,shifted,← field,Force.action]
  rfl

end ChargeLimit.FreeHessian
