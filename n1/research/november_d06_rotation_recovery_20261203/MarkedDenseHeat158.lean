import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06MarkedDenseHeat158

theorem normalized_derivative_scalar (q held : ℚ) :
    q-held+(held-q)/2 = (q-held)/2 := by ring

theorem minimum_split (x y : ℚ) :
    x+y=|x-y|+2*min x y := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · have k : y ≤ x := le_of_not_ge h
    rw [min_eq_right k, abs_of_nonneg (sub_nonneg.mpr k)]; ring

theorem loss_expansion {R : Type*} [NonAssocRing R] (a m : R) :
    a*m + m*a - 2*(a*m*a) = (1-a)*m*a + a*m*(1-a) := by
  simp only [sub_mul, one_mul, mul_sub, mul_one, two_mul]
  abel

theorem two_bit_variance (e k : ℚ) :
    (1-e)*(k*e)^2 + e*(k*(1-e))^2 = k^2*e*(1-e) := by ring

theorem two_mask_slow (x y e : ℚ) :
    ((x+(1-2*e)*y)+((1-2*e)*x+y))/2 = (1-e)*(x+y) := by ring

theorem normalized_logistic_derivative (e k : ℚ) :
    k*e -(k*e)*e = k*e*(1-e) := by ring

theorem same_unit_time (e k : ℚ) (he : e ≠ 0) :
    e⁻¹*(k*e*(1-e)) = k*(1-e) := by
  field_simp

theorem rare_and_strong_prices :
    (41:ℚ)/60 - 2/5 = 17/60 ∧
    (547:ℚ)/32 - 8 + 41/60 - 2/5 = 4501/480 := by norm_num

#print axioms normalized_derivative_scalar
#print axioms minimum_split
#print axioms loss_expansion
#print axioms two_bit_variance
#print axioms two_mask_slow
#print axioms normalized_logistic_derivative
#print axioms same_unit_time
#print axioms rare_and_strong_prices
end D06MarkedDenseHeat158
