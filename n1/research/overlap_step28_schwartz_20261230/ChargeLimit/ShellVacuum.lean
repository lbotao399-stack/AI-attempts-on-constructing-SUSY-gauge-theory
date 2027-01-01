import ChargeLimit.ShellAxes

/-! Exact identity of vacuum actions under extension by zero on the reserved edges. -/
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

def cost (N : ℕ+) := Asymptotic.cost (energy (1:GaugeField N))

lemma center_one (N : ℕ+) : center (1:GaugeField N) = 1 := by
  funext e
  rw [← TreeHaar.free (1:GaugeField N) (center 1) e,Fluctuation.unit]
  rfl

lemma field (u : U N) : Chart.field (extend N u) = fill (1:GaugeField N) (put u) := by
  funext e
  change Chart.link (fun a => extend N u (e,a)) = _
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · rw [TreeHaar.branch_fill]
    exact (congrArg Chart.link (funext fun a => free u _ ⟨Sum.inl p,rfl⟩)).trans Chart.link_zero
  · rw [TreeHaar.last]
    exact (congrArg Chart.link (funext fun a => free u _ ⟨Sum.inr p,rfl⟩)).trans Chart.link_zero
  rw [TreeHaar.free]
  exact congrArg Chart.link (funext fun a => at_idx u (p,a))

lemma action_eq (c : SU2 → ℝ) (u : U N) :
    action c 0 (extend N u) = 4 * cost N u := by
  rw [Chart.classical,field,cost,Asymptotic.cost,energy,center_one,one_mul]
  rfl

lemma cost_smooth (N : ℕ+) : ContDiff ℝ 2 (cost N) := Fluctuation.smooth _

end ChargeLimit.FreeHessian
