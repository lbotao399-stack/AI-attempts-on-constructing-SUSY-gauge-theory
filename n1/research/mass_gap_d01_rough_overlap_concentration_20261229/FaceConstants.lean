import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scalar corner estimates on the full support in faces.md. -/
namespace Overlap.Rough

theorem half_cos {b l : ℝ} (hb : 0 ≤ b) (cap : b ≤ 1/240)
    (hl : 0 ≤ l) (unit : l^2 + b^2 = 1) : 9999/10000 ≤ l ∧ l ≤ 1 := by
  constructor
  · nlinarith [mul_self_le_mul_self hb cap]
  · nlinarith [sq_nonneg b]

theorem corner_constant {b l d : ℝ} (hl : 9999/10000 ≤ l)
    (hi : l ≤ 1) (unit : l^2 + b^2 = 1) (adj : d = 4*b*l) :
    l*(1-l) ≤ 315/10000*d^2 := by
  have h : 19999/10000*(1-l) ≤ b^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hi)]
  have l2 : (9999/10000:ℝ)^2 ≤ l^2 := by nlinarith
  have h' := mul_le_mul_of_nonneg_left l2 (sq_nonneg b)
  rw [adj]
  nlinarith [sq_nonneg (l-1), sq_nonneg b]

theorem corner_odd {c b : ℝ} (hc : c ≤ b) (cap : b ≤ 1/240) :
    c*(1-c) ≤ 21/10000*(2*(1-c)) ∧ c*(1-c) ≤ 1/240 := by
  have k : c ≤ 42/10000 := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right k (show 0 ≤ 1-c by linarith)]
  · nlinarith [sq_nonneg c]

theorem corner_cross {c d : ℝ} (hc : c ≤ 1/240) (hd : d ≤ 1/60) :
    6 * (d/2) ≤ 252/10000 * (2*(1-c)) := by linarith

theorem corner_sum {p e b : ℝ}
    (bound : p ≤ 21/10000 * (6*e) + 315/10000 * (4*b)) :
    p ≤ 126/10000 * e + 126/1000 * b := by linarith

/-- Spin-one bound from the diagonal of the real density. -/
theorem spin_trace {a b c n m : ℝ} (tr : a+b+c = 1)
    (hs : a^2 + b^2 + c^2 ≤ n) (swaps : m = 2 - 2*n) :
    m ≤ 4/3 := by
  nlinarith [sq_nonneg (a-1/3), sq_nonneg (b-1/3), sq_nonneg (c-1/3)]

theorem spin_weight {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ 2*y^2*(4/3)) :
    x ≤ Real.sqrt (8/3) * y := by
  have h' : (Real.sqrt (8/3)*y)^2 = 8/3*y^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8/3)]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (8/3)) hy]

#print axioms Overlap.Rough.half_cos
#print axioms Overlap.Rough.corner_constant
#print axioms Overlap.Rough.corner_odd
#print axioms Overlap.Rough.corner_cross
#print axioms Overlap.Rough.corner_sum
#print axioms Overlap.Rough.spin_trace
#print axioms Overlap.Rough.spin_weight

end Overlap.Rough
