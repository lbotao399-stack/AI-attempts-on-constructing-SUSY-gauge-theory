import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite algebra only. No integration by parts or probability theorem is formalized. -/
namespace D06ShapeFrame164

theorem weighted_divergence_sign (d g q : ℚ) : -(d - g) * q = -d * q + g*q := by
  ring

theorem dual_frame_square (s d t : ℚ) (h : s ≤ d*t) (hs : 0 ≤ s) :
    s^2 ≤ (d*t)^2 := by nlinarith

theorem correction_pair (x d : ℚ) : (x-d)^2 - x^2 = -2*x*d+d^2 := by
  ring

theorem priced_correction :
    -(2 : ℚ)/5 + 4/3 = 14/15 ∧
    -(2 : ℚ)/5 + (4/3)/2 = 4/15 ∧
    -(2 : ℚ)/5 + (41/30)/2 = 17/60 := by
  norm_num

#print axioms weighted_divergence_sign
#print axioms dual_frame_square
#print axioms correction_pair
#print axioms priced_correction

end D06ShapeFrame164
