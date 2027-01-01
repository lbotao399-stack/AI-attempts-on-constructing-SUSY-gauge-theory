import ChargeLimit.WallJacobian
import ChargeLimit.WallPullback

/-! Vacuum reference action in physical units, including the logarithm of the free Haar density. -/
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

def energy (β : ℝ) (X : Chart.Field N) := β * Force.action (Chart.field X) + barrier X

def potential (β : ℝ) (u : Flat N) := energy β (embed N u)

lemma energy_eq (c : SU2 → ℝ) (β : ℝ) :
    energy (N:=N) β = fun X => β/4 * action c 0 X + barrier X := by
  funext X
  rw [energy,Chart.classical,Tree.wilson]
  ring

def radius (L : Bounds c) := min L.radius 1

lemma radius_pos (L : Bounds c) : 0 < radius L := lt_min L.pos one_pos

lemma within (L : Bounds c) (hx : ‖X‖ ≤ radius L) : ‖X‖ ≤ L.radius := (le_min_iff.mp hx).1

lemma small (L : Bounds c) (hx : ‖X‖ ≤ radius L) : ‖X‖ ≤ 1 := (le_min_iff.mp hx).2

lemma smooth (L : Bounds c) (hx : ‖X‖ ≤ radius L) (β : ℝ) :
    ContDiffAt ℝ 2 (energy β) X := by
  rw [energy_eq c]
  exact (contDiffAt_const.mul (L.ready L.zero_le (within L hx)).smooth).add
    (barrier_smooth (small L hx))

lemma in_cube (hr : r ≤ s) (hu : u ∈ closedBall 0 r) : ‖embed N u‖ ≤ s := by
  rw [mem_closedBall,dist_zero_right] at hu
  exact (embed_norm u).trans (hu.trans hr)

lemma regular (L : Bounds c) (hr : r ≤ radius L) (β : ℝ) :
    Potential r (potential (N:=N) β) :=
  fun u hu => (smooth L (in_cube hr hu) β).comp u (embed N).contDiff.contDiffAt

lemma pull (L : Bounds c) (hx : ‖embed N u‖ ≤ radius L) (β : ℝ) (v w : Flat N) :
    hessian (potential β) u v w = hessian (energy β) (embed N u) (embed N v) (embed N w) := by
  simpa only [zero_add] using!
    second_affine (A:=embed N) (e:=u) (b:=0) (g:=energy β)
      (by rw [zero_add]; exact smooth L hx β) v w

end ChargeLimit.BoxLaw
