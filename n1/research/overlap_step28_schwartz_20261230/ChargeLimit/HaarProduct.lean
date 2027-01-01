import ChargeLimit.HaarRegularOne

/-! The differential and absolute Jacobian of the translated coordinate change factor link by link. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

variable {g : SU2} {w z : Vec}

open ContinuousLinearMap

def blocks (x : Links E) (u : Space E) : Space E →L[ℝ] Space E :=
  pi fun i => (linear ((x i)⁻¹).val (u i)).comp (proj i)

lemma links_diff (h : ∀ i, DifferentiableAt ℝ (offset (x i)) (u i)) :
    HasFDerivAt (shift x) (blocks x u) u := by
  rw [show shift x = (fun v : Space E => fun i => offset (x i) (v i)) from rfl]
  rw [blocks,hasFDerivAt_pi]
  intro i
  exact (h i).hasFDerivAt.comp u (hasFDerivAt_apply i _)

lemma jac_links (h : ∀ i, DifferentiableAt ℝ (offset (x i)) (u i)) :
    jac x u = ∏ i, value (x i) (u i) := by
  rw [jac,(links_diff h).fderiv,blocks,ContinuousLinearMap.det_pi,Finset.abs_prod]
  rfl

lemma component_dist {D : Type} [MetricSpace D] {v w : E → D}
    (h : v ∈ closedBall w a) (i : E) : v i ∈ closedBall (w i) a :=
  mem_closedBall.mpr ((dist_le_pi_dist v w i).trans (mem_closedBall.mp h))

lemma combine_dist {D : Type} [MetricSpace D] {v w : E → D} (ha : 0 ≤ a)
    (h : ∀ i, v i ∈ closedBall (w i) a) : v ∈ closedBall w a :=
  mem_closedBall.mpr ((dist_pi_le_iff ha).mpr (fun i => mem_closedBall.mp (h i)))

end ChargeLimit.LocalHaar
