import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Physical heights of the massive regulator

The grid coordinate x is the squared massless height. At m = 1 the
massive height is constant. Otherwise distinct levels stay distinct
for 0 < m < 1, even at x = 0 and x = 1.
-/

noncomputable section
namespace XuGap.Measured.Sea

def height (m x : ℝ) : ℝ := √(x + m*m*(1-x))

variable {m x y : ℝ} (hx : 0 ≤ x) (h1 : x ≤ 1)

theorem height_nonneg (m x : ℝ) : 0 ≤ height m x := Real.sqrt_nonneg _

theorem height_zero (m : ℝ) (hm : 0 ≤ m) : height m 0 = m := by
  simpa only [height,zero_add,sub_zero,mul_one,← sq] using Real.sqrt_sq hm

theorem height_one (m : ℝ) : height m 1 = 1 := by simp [height]

include hx h1

theorem height_sq (m : ℝ) : (height m x)^2 = x + m*m*(1-x) :=
  Real.sq_sqrt (add_nonneg hx (mul_nonneg (mul_self_nonneg _) (sub_nonneg.mpr h1)))

theorem height_bounds (hm : 0 ≤ m) (hb : m ≤ 1) :
    m ≤ height m x ∧ height m x ≤ 1 := by
  have h : 0 ≤ 1-m*m := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left hb hm).trans
    ((mul_one m).trans_le hb))
  constructor
  · apply le_of_sq_le_sq _ (height_nonneg _ _)
    rw [height_sq hx h1]
    nlinarith only [mul_nonneg hx h]
  · apply le_of_sq_le_sq _ zero_le_one
    rw [height_sq hx h1]
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) h]

theorem height_strict (hm : 0 ≤ m) (hb : m < 1) (hxy : x < y) :
    height m x < height m y := by
  have h : 0 < 1-m*m := sub_pos.mpr ((mul_le_mul_of_nonneg_left hb.le hm).trans_lt
    ((mul_one m).trans_lt hb))
  exact Real.sqrt_lt_sqrt (add_nonneg hx (mul_nonneg (mul_self_nonneg _)
    (sub_nonneg.mpr h1))) (by nlinarith only [mul_pos (sub_pos.mpr hxy) h])

#print axioms XuGap.Measured.Sea.height
#print axioms XuGap.Measured.Sea.height_nonneg
#print axioms XuGap.Measured.Sea.height_zero
#print axioms XuGap.Measured.Sea.height_one
#print axioms XuGap.Measured.Sea.height_sq
#print axioms XuGap.Measured.Sea.height_bounds
#print axioms XuGap.Measured.Sea.height_strict

end XuGap.Measured.Sea
