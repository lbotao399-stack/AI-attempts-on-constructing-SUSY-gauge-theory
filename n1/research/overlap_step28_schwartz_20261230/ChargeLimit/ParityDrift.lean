import ChargeLimit.ParityTile
import ChargeLimit.ParityLift

/-! Hessian drift has a second-order zero on a reversed background for reversed test vectors. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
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
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}

lemma Reversed.even (h : Reversed X) (g : Reversed Y) :
    hessian wilson (-X) Y Y = hessian wilson X Y Y := by
  have he := inv_second (some 0) X Y Y
  unfold Reversed at h g
  rw [h,g,map_neg,map_neg,neg_apply,neg_neg] at he
  exact he

lemma read_incidence (X : Chart.Field N) :
    (∑ p ∈ faces N, ‖read p X‖^2) ≤ 6 * Chart.sq X := by
  simpa only [Chart.here_norm] using Chart.incidence X

lemma TileBound.quadratic (m : TileBound M) (hx : Reversed X) (hy : Reversed Y)
    (hs : ‖X‖ ≤ 1) :
    |hessian wilson X Y Y - hessian wilson 0 Y Y| ≤ 6*M*‖X‖^2*Chart.sq Y := by
  have hm := m.pos
  have h : |hessian wilson X Y Y + hessian wilson (-X) Y Y - 2*hessian wilson 0 Y Y| ≤
      12*M*‖X‖^2*Chart.sq Y := by
    simp only [wilson_second,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hg := mul_le_mul_of_nonneg_left (read_incidence Y)
      (by positivity : 0 ≤ 2*M*‖X‖^2)
    rw [Finset.mul_sum] at hg
    refine le_trans ?_ (hg.trans_eq (by ring))
    refine Finset.sum_le_sum fun p _ => ?_
    have he := m.symmetrize ((Chart.read_le p X).trans hs) (read p Y) (read p Y)
    apply he.trans
    rw [pow_two (‖read p Y‖),← mul_assoc (2*M*‖X‖^2)]
    gcongr
    exact Chart.read_le _ _
  rw [hx.even hy] at h
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2]

end ChargeLimit.BoxLaw
