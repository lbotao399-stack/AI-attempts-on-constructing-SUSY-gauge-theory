import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-! Compensation in a normed vector of measured coefficients. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compensated (d G κ q : ℝ) (hq : q ≠ 0) (v : E) :
    (d*G) • v + (d*(G - 2*κ/q)) • (-v) = (2*d*κ/q) • v := by
  rw [smul_neg, ← neg_smul, ← add_smul]
  congr 1
  field_simp
  ring

theorem charged (d G κ q i j : ℝ) (hq : q ≠ 0) (v : E) :
    (-q*i) • ((d*G) • v + (d*(G - 2*κ/q)) • (-v)) +
    (-j) • ((-2*d*κ) • v) = (2*d*κ*(j-i)) • v := by
  rw [compensated d G κ q hq, smul_smul, smul_smul, ← add_smul]
  congr 1
  field_simp
  ring

theorem charged_error (d G κ q i j : ℝ) (hq : q ≠ 0) (v A B C : E) :
    ‖(-q*i) • (A + (d*(G - 2*κ/q)) • C) + (-j) • B -
      (2*d*κ*(j-i)) • v‖ ≤
    |q*i| * (‖A - (d*G) • v‖ + |d*(G - 2*κ/q)| * ‖C + v‖) +
    |j| * ‖B - (-2*d*κ) • v‖ := by
  rw [← charged d G κ q i j hq v, add_sub_add_comm, ← smul_sub, ← smul_sub,
    add_sub_add_comm, ← smul_sub, sub_neg_eq_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, neg_mul, abs_neg, abs_neg]
  refine add_le_add_right ?_ _
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs] using
    norm_add_le (A - (d*G) • v) ((d*(G - 2*κ/q)) • (C + v))

#print axioms Overlap.Rays.compensated
#print axioms Overlap.Rays.charged
#print axioms Overlap.Rays.charged_error

end Overlap.Rays
