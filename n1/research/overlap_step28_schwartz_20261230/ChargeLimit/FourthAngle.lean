import ChargeLimit.PulseMajor

/-! An even smooth continuation agreeing pointwise with the exact logarithmic Haar factor on the unit chart. -/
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

def buffer : ContDiffBump (0:ℝ) := ⟨1,5/4,one_pos,by norm_num⟩

lemma buffer_pos (t : ℝ) : 0 < Real.cos (buffer t * t) := by
  have h : |buffer t * t| ≤ 5/4 := by
    rcases le_total (5/4) |t| with ht|ht
    · rw [buffer.zero_of_le_dist (by simpa [buffer,Real.dist_eq] using ht),zero_mul,abs_zero]
      norm_num
    rw [abs_mul,abs_of_nonneg buffer.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) buffer.le_one).trans ht
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp (by linarith only [h,Real.pi_gt_three]))

def angleCost (t : ℝ) := -Real.log (Real.cos (buffer t * t))

lemma angleCost_even (t : ℝ) : angleCost (-t) = angleCost t := by
  rw [angleCost,angleCost,buffer.neg,mul_neg,Real.cos_neg]

lemma angleCost_smooth : ContDiff ℝ ∞ angleCost :=
  (((buffer.contDiff.mul contDiff_id).cos).log (fun x => (buffer_pos x).ne')).neg

lemma angleCost_eq (ht : |t| ≤ 1) : angleCost t = -Real.log (Real.cos t) := by
  rw [angleCost,buffer.one_of_mem_closedBall (by simpa [buffer,Real.dist_eq] using ht),one_mul]

def haarCost (X : Chart.Field N) := ∑ e : TreeHaar.Free N, angleCost (X (mid e))

lemma haarCost_smooth (N : ℕ+) : ContDiff ℝ ∞ (haarCost (N:=N)) :=
  ContDiff.sum fun e _ => angleCost_smooth.comp (contDiff_apply ℝ ℝ (mid e))

lemma haarCost_eq (hx : ‖X‖ ≤ 1) : haarCost X = barrier X :=
  Finset.sum_congr rfl fun e _ => angleCost_eq (middle_bound hx e)

lemma haarCost_near (hx : ‖X‖ < 1) : haarCost =ᶠ[𝓝 X] barrier := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with Y hY
  exact haarCost_eq hY.le

end ChargeLimit.BoxLaw
