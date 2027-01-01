import ChargeLimit.BrickSquare
import ChargeLimit.BrickFace

/-! The linear Taylor term in each local Hessian cancels exactly after integration. -/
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

def localChange (f : Face N) (A B : Box) (u : Flat N) :=
  localH (visible f u) A B - localH 0 A B

def tangent (f : Face N) (A B : Box) : Flat N →ₗ[ℝ] ℝ where
  toFun u := fderiv ℝ localH 0 (visible f u) A B
  map_add' u v := by simp only [map_add,add_apply]
  map_smul' t u := by simp only [map_smul,smul_apply,RingHom.id_apply]

lemma change_regular (r : ℝ) (f : Face N) (A B : Box) :
    Regular r (localChange f A B) := by
  intro u _
  have he := smooth_local.continuous.comp (visible f).continuous
  exact ((he.continuousAt.clm_apply continuousAt_const).clm_apply
    continuousAt_const).sub continuousAt_const

lemma Region.visible_small (R : Region L r β) (hu : u ∈ closedBall 0 r) (f : Face N) :
    ‖visible f u‖ ≤ 1 :=
  (Chart.read_le f (embed N u)).trans (small L (R.bound hu))

theorem Region.change (R : Region L r β) (h : TileBound M) (f : Face N) (A B : Box) :
    |avg r β (localChange f A B)| ≤ 12288*M/β * ‖A‖ * ‖B‖ := by
  let D := M * ‖A‖ * ‖B‖
  have hm := h.pos
  have hd : 0 ≤ D := by unfold D; positivity
  have hl : Regular r (tangent f A B) := fun _ _ =>
    (tangent f A B).continuous_of_finiteDimensional.continuousAt
  have hf := change_regular r f A B
  have hg : Regular r (fun u => D * ‖visible f u‖^2) :=
    fun _ _ => continuousAt_const.mul ((visible f).continuous.continuousAt.norm.pow _)
  have he := R.dominated (hf.sub hl) hg (fun u hu =>
    (h.taylor (R.visible_small hu f) A B).trans_eq (by unfold D; ring))
  rw [R.sub hf hl,R.linear,sub_zero,avg_scale] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (R.face f) hd).trans_eq (by unfold D; ring))

end ChargeLimit.BoxLaw
