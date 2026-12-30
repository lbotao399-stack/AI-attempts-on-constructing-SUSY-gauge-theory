import XuGap.WardGramOriginal
import XuGap.WardGramPositive
import XuGap.WardGramSharp

/-!
# The normalized power-profile estimate for any numerator
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.WardGram

variable {n : ℕ} [NeZero n] (β m : ℝ) (p : ℕ) {a : ℝ} (r : ℕ)

theorem profile_denominator (e : Even n) (hm : 0 ≤ m) (hp : 0 < p)
    (ha : 0 < a) (hr : 0 < r) {C : ℝ} (hc : 0 ≤ C) (cells : ℕ)
    (h : PowerProfile β m p a r n (C*cells)) :
    0 < (denominator (n := n) β m).re := by
  rw [← same_vacuum β m p e hm hp, Complex.ofReal_re]
  have ht := (comparison_pos (n := n) β m p ha).trans_le
    (sharp_cells β m p a r hp ha hr hc cells h)
  exact pos_of_mul_pos_right ht (pow_nonneg (Real.exp_pos _).le _)

theorem profile_cancel (e : Even n) (hm : 0 ≤ m) (hp : 0 < p)
    (ha : 0 < a) (hr : 0 < r) {C : ℝ} (hc : 0 ≤ C) (cells : ℕ)
    (h : PowerProfile β m p a r n (C*cells)) {Z : ℂ} {b : ℝ} (hb : 0 ≤ b)
    (hz : ‖Z‖ ≤ comparison β m p a n * b) :
    ‖Z / denominator (n := n) β m‖ ≤ Real.exp (r*C/2) ^ cells * b := by
  have hx := sharp_cells β m p a r hp ha hr hc cells h
  have hd : 0 < ‖denominator (n := n) β m‖ :=
    (profile_denominator β m p r e hm hp ha hr hc cells h).trans_le (Complex.re_le_norm _)
  rw [norm_div,div_le_iff₀ hd,← same_vacuum β m p e hm hp,
    Complex.norm_of_nonneg (comparison_nonneg _ _ _ _)]
  exact (hz.trans (mul_le_mul_of_nonneg_right hx hb)).trans_eq (by ring)

#print axioms XuGap.WardGram.profile_denominator
#print axioms XuGap.WardGram.profile_cancel

end XuGap.WardGram
