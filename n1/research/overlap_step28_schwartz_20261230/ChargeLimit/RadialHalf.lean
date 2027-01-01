import ChargeLimit.HarvestLimit

/-! Coercivity of the physical reference energy under contraction of all free variables. -/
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

lemma half_barrier (hx : ‖X‖ ≤ 1) :
    barrier ((1/2:ℝ) • X) ≤ barrier X := by
  refine Finset.sum_le_sum fun e _ => neg_le_neg (Real.log_le_log (cos_pos hx e) ?_)
  rw [Pi.smul_apply,smul_eq_mul,← Real.cos_abs,← Real.cos_abs (1/2*X (mid e))]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_
  · linarith only [middle_bound hx e,Real.pi_gt_three]
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith only [abs_nonneg (X (mid e))]

lemma half_action (L : Bounds c) (hx : ‖X‖ ≤ L.radius) (hf : Chart.Free X) :
    Chart.sq X / 512 ≤ action c 0 X - action c 0 ((1/2:ℝ) • X) := by
  let Z := (1/2:ℝ) • X
  have hz : ‖Z‖ ≤ L.radius := by
    simp only [Z,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [hx,norm_nonneg X]
  have h : Chart.Free Z := fun x hx => by simp [Z,hf _ hx]
  have eq : X - Z = Z := by unfold Z; module
  have lo := L.quadratic L.zero_le hx hz (hf.sub h)
  have hi := L.quadratic L.zero_le L.origin hz
    ((show Chart.Free (0:Chart.Field N) from fun _ _ => rfl).sub h)
  have mid := L.minimum L.zero_le hz L.origin (by simpa using h)
    (Chart.grad_eq_zero.mpr fun Y _ => L.stationary L.zero_le Y)
  rw [eq] at lo
  rw [zero_sub,map_neg,show Chart.sq (-Z) = Chart.sq Z by simp [Chart.sq],Bounds.zero_action] at hi
  rw [sub_zero,Bounds.zero_action] at mid
  have hsq : Chart.sq Z = (1/2:ℝ)^2 * Chart.sq X := Bounds.sq_smul _ _
  have hn : 0 ≤ Chart.sq X := Finset.sum_nonneg fun i _ => sq_nonneg _
  change _ ≤ action c 0 X - action c 0 Z
  linarith only [lo,hi,mid,hsq,hn]

theorem Region.half (R : Region L r β) (hu : u ∈ closedBall 0 r) :
    β * (∑ i, u i ^ 2) / 2048 ≤
      potential β u - potential β ((1/2:ℝ) • u) := by
  have h := half_action L (BoxLaw.within L (R.bound hu)) (free u)
  rw [embed_sq] at h
  simp only [potential,energy_eq c,map_smul]
  linarith only [mul_le_mul_of_nonneg_left h R.beta.le,half_barrier (small L (R.bound hu))]

end ChargeLimit.BoxLaw
