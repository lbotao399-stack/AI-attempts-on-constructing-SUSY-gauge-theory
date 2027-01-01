import ChargeLimit.BrickStiff

/-! The score of an inserted velocity and its exact derivative on the integration fiber. -/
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
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}

def score (β : ℝ) (Y : Chart.Field N) (u : Flat N) :=
  fderiv ℝ (energy β) (embed N u) Y

def Optimal (Y : Chart.Field N) :=
  ∀ Z : Chart.Field N, Chart.Free Z → hessian wilson 0 Y Z = 0

theorem optimal (d : Coarse N) : Optimal (lift d) := by
  obtain ⟨c,hc⟩ := Paper.smooth_cutoff
  obtain ⟨L⟩ := Chart.bounds hc
  intro Z hz
  have he := L.orthogonal L.zero_le L.origin (Chart.unit (cross N d)) hz
  rw [← LocalResponse.lift_eq L,wilson_hess L (by simpa using (radius_pos L).le)] at he
  linarith only [he]

lemma Region.score_smooth (R : Region L r β) (Y : Chart.Field N) :
    Smooth r (score β Y) :=
  fun u hu => ((Chart.one (smooth L (R.bound hu) β)).comp u
    (embed N).contDiff.contDiffAt).clm_apply contDiffAt_const

lemma Region.partial_score (R : Region L r β) (hu : u ∈ closedBall 0 r)
    (Y : Chart.Field N) (i : I N) :
    partialAt (score β Y) i u = stiffness β Y (Chart.unit (idx N i)) u := by
  have hh := smooth L (R.bound hu) β
  have he := (((Chart.one hh).differentiableAt one_ne_zero).hasFDerivAt.comp u
    (embed N).hasFDerivAt).clm_apply (hasFDerivAt_const Y u)
  have hv : fderiv ℝ (score β Y) u = _ := he.fderiv
  unfold partialAt stiffness hessian
  rw [hv]
  simpa only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    map_zero,zero_add,zero_apply,embed_axis] using
      hh.isSymmSndFDerivAt (by norm_num) (Chart.unit (idx N i)) Y

end ChargeLimit.BoxLaw
