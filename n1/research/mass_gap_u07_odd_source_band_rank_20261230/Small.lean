import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A numerical inequality with a linear cost only on the upper tail. -/
noncomputable section
namespace ParityRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000


theorem modulus_bound {μ z p l w h : ℂ} {d v : ℝ}
    (hs : z = p+l+w+h) (hw : ‖w‖ ≤ ‖μ‖ / 2) (hh : ‖h‖ ≤ d)
    (ht : ‖p‖^2 + ‖l‖^2 ≤ v) :
    ‖μ‖^2/16 ≤ ‖z-μ‖^2 + v + ‖μ‖ * d := by
  have hm : ‖μ‖ ≤ ‖z-μ‖ + ‖z‖ := by
    rw [norm_sub_rev]
    exact (le_of_eq (congrArg norm (sub_add_cancel μ z).symm)).trans (norm_add_le _ _)
  have hi : ‖μ‖ / 2 ≤ ‖z-μ‖ + ‖p‖ + ‖l‖ + d := by
    have hz := norm_add_le (p+l+w) h
    rw [← hs] at hz
    linarith [norm_add_le (p+l) w,norm_add_le p l]
  have hd := (norm_nonneg h).trans hh
  nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg μ),sq_nonneg (‖μ‖-4*‖z-μ‖),
    sq_nonneg (‖μ‖-4*‖p‖),sq_nonneg (‖μ‖-4*‖l‖),mul_nonneg (norm_nonneg μ) hd]

#print axioms ParityRank.modulus_bound

end ParityRank
end
