import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06SingletonRadialHeld167

theorem squared_difference_bound (x y : ℚ) :
    (x-y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x+y)]

theorem common_mass_price (x y c : ℚ) (hc : c = min x y) :
    (x-c)+(y-c)=|x-y| := by
  subst c
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonpos (by linarith : x-y ≤ 0)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith : 0 ≤ x-y)]
    ring

theorem held_residual_algebra (u pu q pq : ℚ) :
    u*q = pu*pq+pu*(q-pq)+(u-pu)*q := by ring

theorem actual_energy_price :
    (4 : ℚ)/3/2-2/5=4/15 := by norm_num

#print axioms squared_difference_bound
#print axioms common_mass_price
#print axioms held_residual_algebra
#print axioms actual_energy_price
end D06SingletonRadialHeld167
