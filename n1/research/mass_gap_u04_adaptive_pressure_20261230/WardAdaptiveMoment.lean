import XuGap.WardAdaptiveInsertion
import XuGap.WardDefectExtract

/-!
# Sharp factorial growth of all effective-count moments
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem effective_moment (hp : 0 < p) {b : ℝ} (hb : 0 < b) (k : ℕ)
    {C : ℝ} (hc : 0 ≤ C) (hC : ((k*(4*p)).factorial:ℝ) ≤ C^(4*p)) :
    count A p b ^ k * pressure A p 0 ≤ C * reference A p (k*(4*p)) b := by
  have h := effective_power A p hb (k*(4*p))
  apply le_of_pow_le_pow_left₀ (show 4*p ≠ 0 by positivity)
    (mul_nonneg hc (reference_nn _ _ _ _))
  rw [mul_pow,mul_pow,← pow_mul,← bare_reference A p hp b,reference_pow _ _ _ _ hp,
    reference_pow _ _ _ _ hp]
  exact h.trans (mul_le_mul_of_nonneg_right hC (retained_nn _ _ _ _))

#print axioms XuGap.WardAdaptive.effective_moment

end XuGap.WardAdaptive
