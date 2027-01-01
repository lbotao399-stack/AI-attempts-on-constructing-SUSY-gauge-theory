import ChargeLimit.BoxSpace
import ChargeLimit.HaarUniform
import ChargeLimit.HaarLogCos

/-! Negative log of the true Haar density in the free middle angles. -/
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

abbrev mid (e : TreeHaar.Free N) : Index N := idx N (e,1)

def barrier (X : Chart.Field N) := ∑ e : TreeHaar.Free N, -Real.log (Real.cos (X (mid e)))

def secSq (s : ℝ) := 1 / (Real.cos s)^2

lemma middle_bound (hx : ‖X‖ ≤ 1) (e : TreeHaar.Free N) : |X (mid e)| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ _).trans hx

lemma cos_pos (hx : ‖X‖ ≤ 1) (e : TreeHaar.Free N) : 0 < Real.cos (X (mid e)) :=
  (LocalHaar.log_cos (middle_bound hx e)).1

lemma sec_range (hs : |s| ≤ 1) : 0 < secSq s ∧ secSq s ≤ 4 := by
  have h : 1/2 ≤ Real.cos s :=
    by nlinarith only [LocalHaar.cos_floor s,hs,sq_abs s,abs_nonneg s]
  have hp : 0 < Real.cos s := by linarith
  rw [secSq]
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by nlinarith)⟩

lemma barrier_factor (hu : ‖u‖ ≤ 1) :
    Real.exp (-barrier (embed N u)) = LocalHaar.cosines (pack N u) := by
  have he := (embed_norm u).trans hu
  rw [barrier,← Finset.sum_neg_distrib,Real.exp_sum,LocalHaar.cosines]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [neg_neg,Real.exp_log (cos_pos he e)]
  change Real.cos (embed N u (idx N (e,1))) = |Real.cos (u (e,1))|
  rw [embedded,abs_of_pos (by simpa only [mid,embedded] using cos_pos he e)]

lemma barrier_at (hp : ∀ e, 0 < Real.cos (X (mid e))) : ContDiffAt ℝ 2 barrier X := by
  unfold barrier
  exact ContDiffAt.sum fun e _ =>
    (((contDiff_apply ℝ ℝ (mid e)).contDiffAt.cos).log (hp e).ne').neg

lemma barrier_smooth (hx : ‖X‖ ≤ 1) : ContDiffAt ℝ 2 barrier X := barrier_at (cos_pos hx)

lemma log_cos_deriv (hs : 0 < Real.cos s) :
    HasDerivAt (fun x => -Real.log (Real.cos x)) (Real.tan s) s := by
  simpa only [neg_div,neg_neg,Real.tan_eq_sin_div_cos,Pi.neg_def] using!
    ((Real.hasDerivAt_cos s).log hs.ne').neg

end ChargeLimit.BoxLaw
