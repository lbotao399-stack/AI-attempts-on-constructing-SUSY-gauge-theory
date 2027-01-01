import ChargeLimit.BrickFace

/-! The physical Wilson action and both Fréchet derivatives as sums over fixed-size faces. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)

def wilson (X : Chart.Field N) := Force.action (Chart.field X)

lemma decompose (X : Chart.Field N) : wilson X = ∑ f ∈ faces N, cell (read f X) := rfl

theorem smooth_wilson (N : ℕ+) : ContDiff ℝ ∞ (wilson (N:=N)) := by
  rw [funext decompose]
  exact ContDiff.sum fun f _ => smooth_cell.comp (readL f).toContinuousLinearMap.contDiff

lemma ordinary (X : Chart.Field N) : ContDiffAt ℝ 2 wilson X :=
  (contDiff_infty.mp (smooth_wilson N) 2).contDiffAt

lemma wilson_first (X Y : Chart.Field N) :
    fderiv ℝ wilson X Y = ∑ f ∈ faces N, fderiv ℝ cell (read f X) (read f Y) := by
  have h := Chart.first (f:=wilson) (u:=Y) (x:=X) (t:=0)
    (by rw [Chart.start]; exact ordinary X)
  rw [Chart.start] at h
  apply h.unique
  simp_rw [decompose]
  apply HasDerivAt.fun_sum
  intro f _
  have he := Chart.first (f:=cell) (u:=read f Y) (x:=read f X) (t:=0)
    (contDiff_infty.mp smooth_cell 2).contDiffAt
  rw [Chart.start] at he
  exact he

lemma wilson_second (X Y Z : Chart.Field N) :
    hessian wilson X Y Z = ∑ f ∈ faces N, localH (read f X) (read f Y) (read f Z) := by
  have h := Chart.second (f:=wilson) (u:=Y) (x:=X) (t:=0)
    (by rw [Chart.start]; exact ordinary X) Z
  rw [Chart.start] at h
  apply h.unique
  simp_rw [wilson_first]
  apply HasDerivAt.fun_sum
  intro f _
  have he := Chart.second (f:=cell) (u:=read f Y) (x:=read f X) (t:=0)
    (contDiff_infty.mp smooth_cell 2).contDiffAt (read f Z)
  rw [Chart.start] at he
  exact he

lemma energy_hess (hx : ‖X‖ ≤ 1) (β : ℝ) (Y Z : Chart.Field N) :
    hessian (energy β) X Y Z =
      β * hessian wilson X Y Z + hessian barrier X Y Z :=
  linear_second (ordinary X) (barrier_smooth hx) β Y Z

lemma wilson_hess (L : Bounds c) (hx : ‖X‖ ≤ radius L) (Y Z : Chart.Field N) :
    hessian (action c 0) X Y Z = 4 * hessian wilson X Y Z := by
  have he := energy_second L hx 4 Y Z
  rw [energy_hess (small L hx),barrier_second (small L hx)] at he
  linarith only [he]

end ChargeLimit.BoxLaw
