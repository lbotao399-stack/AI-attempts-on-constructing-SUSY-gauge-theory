import XuGap.TransportLabels

/-! One true clipped channel anchored in its own orientation. -/
noncomputable section
namespace XuGap.LocalIndex
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {b c t r k v : ℝ} {m : Bool}

def direct (b c t r : ℝ) := if r ≤ t then c*r^2/2 else b*t*r

def clipped (b c t r v : ℝ) (m : Bool) :=
  direct b c t r + if m then v^2/2 else 0

def weak (c t r k v : ℝ) (m : Bool) :=
  (if r ≤ t then c*k^2/2 else 0) + if m then v^2/2 else 0

theorem weak_lower (hc : 0 ≤ c) (hk : k^2 ≤ r^2) :
    weak c t r k v m + b * strongCost t r ≤ clipped b c t r v m := by
  unfold clipped direct weak strongCost
  by_cases h : r ≤ t
  · simp only [if_pos h,if_neg (not_lt.mpr h),mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hk hc]
  · simp only [if_neg h,if_pos (lt_of_not_ge h)]
    exact le_of_eq (by ring)

theorem weak_pos (hc : 0 ≤ c) (t r k v : ℝ) (m : Bool) : 0 ≤ weak c t r k v m := by
  unfold weak
  split_ifs <;> positivity

theorem clip_pos (hc : 0 ≤ c) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (r v : ℝ) (m : Bool) : 0 ≤ clipped b c t r v m :=
  (add_nonneg (weak_pos hc t r r v m) (mul_nonneg hb (strong_nonneg ht r))).trans
    (weak_lower hc le_rfl)

theorem chord_price (hc : 0 ≤ c) (hk : k^2 = r^2 * (1-r^2/4)) :
    weak c t r k v m + b * strongCost t r ≤ clipped b c t r v m :=
  weak_lower hc (by nlinarith [sq_nonneg (r^2)])

#print axioms XuGap.LocalIndex.direct
#print axioms XuGap.LocalIndex.clipped
#print axioms XuGap.LocalIndex.weak
#print axioms XuGap.LocalIndex.weak_lower
#print axioms XuGap.LocalIndex.weak_pos
#print axioms XuGap.LocalIndex.clip_pos
#print axioms XuGap.LocalIndex.chord_price

end XuGap.LocalIndex
end
