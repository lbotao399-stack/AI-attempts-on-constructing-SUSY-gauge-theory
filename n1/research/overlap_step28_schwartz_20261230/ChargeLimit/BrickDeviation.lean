import ChargeLimit.BrickCenter
import ChargeLimit.BrickWilson

/-! After multiplication by beta, the mean deviation of the Wilson Hessian has a uniform local bound. -/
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

def deviation (Y Z : Chart.Field N) (u : Flat N) :=
  hessian wilson (embed N u) Y Z - hessian wilson 0 Y Z

lemma deviation_eq (Y Z : Chart.Field N) (u : Flat N) :
    deviation Y Z u = ∑ f ∈ faces N, localChange f (read f Y) (read f Z) u := by
  rw [deviation,wilson_second,wilson_second,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma regular_deviation (r : ℝ) (Y Z : Chart.Field N) : Regular r (deviation Y Z) := by
  intro u hu
  rw [funext (deviation_eq Y Z)]
  exact tendsto_finsetSum _ fun f _ => change_regular _ _ _ _ u hu

theorem Region.wilson_mean (R : Region L r β) (h : TileBound M) (Y Z : Chart.Field N) :
    |avg r β (fun u => β * deviation Y Z u)| ≤
      12288*M * ∑ f ∈ faces N, ‖read f Y‖ * ‖read f Z‖ := by
  have hp := R.beta
  rw [avg_scale,abs_mul,abs_of_pos hp,funext (deviation_eq Y Z),
    R.finite_sum _ (g:=fun f => localChange f (read f Y) (read f Z))
      (fun f _ => change_regular _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hp.le).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  exact (mul_le_mul_of_nonneg_left (R.change h _ _ _) hp.le).trans_eq (by field_simp)

end ChargeLimit.BoxLaw
