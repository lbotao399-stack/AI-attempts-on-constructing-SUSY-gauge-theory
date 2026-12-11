import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D06LiteralFlat160

theorem rooted_step_stokes (t tail head up rt : ℚ) :
    (tail + t - head) - (tail + up - rt) =
    t + rt - up - head := by ring

theorem off_diagonal_reflection (x : ℚ) (h : x = -x) : x = 0 := by
  have hh : 2 * x = 0 := by calc
    2 * x = x + x := by ring
    _ = 0 := (congrArg (fun y : ℚ => y + x) h).trans (neg_add_cancel x)
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

theorem cubic_radial_coefficient :
    (3 : ℚ) * (-(6 - 2))^2 + 3 * (-(-2 - 2))^2 = 96 := by norm_num

theorem wilson_wick_coefficient :
    (2 : ℚ) * 3 * 4^2 * (96 / 4^2) = 576 := by norm_num

theorem first_band_price :
    -(2 : ℚ) + 8/5 + 4*(1+1/5) = 22/5 := by norm_num

#print axioms rooted_step_stokes
#print axioms off_diagonal_reflection
#print axioms cubic_radial_coefficient
#print axioms wilson_wick_coefficient
#print axioms first_band_price
end D06LiteralFlat160
