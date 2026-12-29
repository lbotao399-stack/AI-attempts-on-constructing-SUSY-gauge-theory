import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Separated
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Compare two local corrections on a third region.
The common large microscopic row cancels before the high norm is taken. -/
theorem splice_bound (R S HR HS : E) (D D' Q : E →L[ℂ] E) (c : ℝ)
    (cp : 0 ≤ c) (cover : ∀ z, ‖z‖ ≤ ‖D z‖ + ‖D' z‖)
    (ca : ∀ z, ‖D' z‖ ≤ ‖z‖) (cb : ∀ z, ‖Q z‖ ≤ ‖z‖)
    (right : ‖Q R‖ ≤ ‖D R‖) (left : ‖Q S‖ ≤ ‖D' S‖)
    (detect : ‖R - S - (HR - HS)‖ ≤ c * ‖Q (R - S - (HR - HS))‖) :
    ‖R‖ ≤ (1+c) * (‖D R‖ + ‖D' S‖ + (‖HR‖ + ‖HS‖)) := by
  have g : ‖Q (R - S - (HR-HS))‖ ≤ ‖D R‖ + ‖D' S‖ + (‖HR‖ + ‖HS‖) := by
    rw [map_sub, map_sub Q R S]
    exact (norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add right left))
      ((cb _).trans (norm_sub_le _ _)))
  have w := detect.trans (mul_le_mul_of_nonneg_left g cp)
  have h : ‖R - S‖ ≤ ‖R - S - (HR-HS)‖ + (‖HR‖ + ‖HS‖) := by
    have t := norm_add_le (R - S - (HR-HS)) (HR-HS)
    rw [sub_add_cancel] at t
    exact t.trans (by gcongr; exact norm_sub_le _ _)
  have k : ‖D' R‖ ≤ ‖R - S‖ + ‖D' S‖ := by
    have t := norm_add_le (D' (R - S)) (D' S)
    rw [← map_add, sub_add_cancel] at t
    exact t.trans (add_le_add (ca _) le_rfl)
  linarith only [cover R,w,h,k]

/-- Orthogonality ensures that a compulsory contact cannot cancel
a true positive-space response in the final residual. -/
theorem positive_part {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (ortho : ⟪x,y⟫_ℂ = 0) : ‖x‖ ≤ ‖x - y‖ := by
  have t := @norm_sub_sq ℂ _ _ _ _ x y
  rw [ortho, map_zero] at t
  nlinarith [norm_nonneg (x-y), sq_nonneg ‖y‖]

/-- Restore the measured coefficients only on the high complement.
Here b is a bound for the inverse on that complement. -/
theorem restore_bound (x f : E) (Z I A K H : E →L[ℂ] E)
    (b t : ℝ)
    (ker : K x = K f) (lift : ∀ y, A y = I (Z y))
    (high : ∀ y, ‖H y‖ ≤ b * ‖y‖) (low : ∀ y, ‖I y‖ ≤ t * ‖y‖)
    (sel : ∀ y, ‖H y‖ ≤ ‖Z y‖)
    (k : ∀ y, ‖K y‖ ≤ ‖y‖) (a : ∀ y, ‖A y‖ ≤ ‖y‖) :
    ‖K x‖ + ‖A x‖ + ‖H x‖ ≤ (2+b) * ‖f‖ + (1+t) * ‖Z (x-f)‖ := by
  have hx : ‖A x‖ ≤ t * ‖Z (x-f)‖ + ‖f‖ := by
    have h := norm_add_le (A (x-f)) (A f)
    rw [← map_add,sub_add_cancel] at h
    rw [lift (x-f)] at h
    exact h.trans (add_le_add (low _) (a _))
  have hy : ‖H x‖ ≤ ‖Z (x-f)‖ + b * ‖f‖ := by
    have h := norm_add_le (H (x-f)) (H f)
    rw [← map_add,sub_add_cancel] at h
    exact h.trans (add_le_add (sel _) (high _))
  rw [ker]
  linarith only [k f,hx,hy]

#print axioms Overlap.Separated.splice_bound
#print axioms Overlap.Separated.positive_part
#print axioms Overlap.Separated.restore_bound

end Overlap.Separated
