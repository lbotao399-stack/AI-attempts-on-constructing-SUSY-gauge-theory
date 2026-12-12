import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D06.FiniteHorizonJoin164

theorem transient_cross_increment (oldState newState mixedX mixedY : ℚ) :
    newState - mixedX - mixedY + oldState =
      (oldState - mixedX) + (oldState - mixedY) + (newState - oldState) := by
  ring

theorem half_step_nonstationary (c : ℚ) :
    ((1+c)/2) * (1 - 2*(1/8)) + ((1-c)/2) * (-1 + 2*(3/8))
      = 1/4+c/2 := by
  ring

theorem two_time_square (normsq corr : ℚ) :
    normsq + normsq - 2*corr = 2*(normsq-corr) := by
  ring

theorem endpoint_scales :
    (8 : ℚ)/9/4 = (4/3 - 8/9)/2 ∧
    (8 : ℚ)/9/4 = 2/9 ∧
    (0 : ℚ) < 2*(2/9)-2/5 ∧
    (2 : ℚ)*(2/9)-2/5 = 2/45 := by
  norm_num

theorem finite_comparison_horizon (k : ℚ) (hk : 0 < k) :
    0 < 2*((4/5+k)/4)-2/5 ∧ ((4/5+k)/2)-2/5 = k/2 := by
  constructor <;> linarith

theorem comparator_cap_absorbs_boundary (s b : ℚ) (h : 0 ≤ b) (h' : s ≤ 1) :
    s*b ≤ b := by
  nlinarith

#print axioms transient_cross_increment
#print axioms half_step_nonstationary
#print axioms two_time_square
#print axioms endpoint_scales
#print axioms finite_comparison_horizon
#print axioms comparator_cap_absorbs_boundary
end D06.FiniteHorizonJoin164
