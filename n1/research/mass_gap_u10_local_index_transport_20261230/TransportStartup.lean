import XuGap.TransportRow

/-! Bare Wilson insertion and true strong linear row at the same anchor. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {b c t r v z : ℝ} {m : Bool}

def leftOver (b c t r : ℝ) (m : Bool) :=
  if t < r then r^2/2-b*t*r else if m then 0 else (1-c)*r^2/2

theorem large_left (h : t < r) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (1-2*b)*r^2/2 ≤ leftOver b c t r m := by
  rw [leftOver,if_pos h]
  linarith only [mul_le_mul_of_nonneg_left h.le (mul_nonneg hb hr)]

theorem left_pos (hr : 0 ≤ r) (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (hc : c ≤ 1) : 0 ≤ leftOver b c t r m := by
  by_cases h : t < r
  · exact le_trans (div_nonneg (mul_nonneg (by linarith only [hb']) (sq_nonneg r))
      (by norm_num)) (large_left h hr hb)
  · rw [leftOver,if_neg h]
    split
    · exact le_rfl
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg _)) (by norm_num)

theorem split_failed (b c t r v : ℝ) :
    r^2/2 = clipped b c t r v false + leftOver b c t r false := by
  by_cases h : t < r
  · simp only [clipped, direct,leftOver,if_pos h,if_neg (not_le.mpr h),Bool.false_eq_true,
      if_false]; ring
  simp only [clipped,direct,leftOver,if_neg h,if_pos (not_lt.mp h),Bool.false_eq_true,if_false]
  ring

theorem bare_to_clip {δ : ℝ} (hd : 0 ≤ δ) (hz : 0 ≤ z)
    (hm : m = true → r ≤ t)
    (ht : m = true → r^2/2 - (c*r^2/2+v^2/2) ≤ δ) :
    -z*leftOver b c t r m + (9/10)*z*(r^2/2) ≤
      (9/10)*z*clipped b c t r v m - z/10 * leftOver b c t r m + (9/10)*z*δ := by
  have h : r^2/2 ≤ clipped b c t r v m + leftOver b c t r m + δ := by
    cases m with
    | false => exact (split_failed b c t r v).le.trans (le_add_of_nonneg_right hd)
    | true =>
      simp only [clipped,direct,leftOver,if_pos (hm rfl),if_neg (not_lt.mpr (hm rfl)),
        if_true]
      linarith only [ht rfl]
  linarith only [mul_le_mul_of_nonneg_left h hz]

#print axioms XuGap.LocalIndex.leftOver
#print axioms XuGap.LocalIndex.large_left
#print axioms XuGap.LocalIndex.left_pos
#print axioms XuGap.LocalIndex.split_failed
#print axioms XuGap.LocalIndex.bare_to_clip

end XuGap.LocalIndex
end
