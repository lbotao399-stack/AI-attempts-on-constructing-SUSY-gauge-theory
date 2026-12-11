import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace D06FullTimeDenseE14

theorem fourth_order_reference
    (f₀ f₁ f₂ f₃ h : ℚ) (h0 : h ≠ 0) :
    (-(11/6)*f₀
      +3*(f₀+h*f₁+h^2*f₂+h^3*f₃)
      -(3/2)*(f₀+(2*h)*f₁+(2*h)^2*f₂+(2*h)^3*f₃)
      +(1/3)*(f₀+(3*h)*f₁+(3*h)^2*f₂+(3*h)^3*f₃))/h = f₁ := by
  have hx :
    -(11/6)*f₀
      +3*(f₀+h*f₁+h^2*f₂+h^3*f₃)
      -(3/2)*(f₀+(2*h)*f₁+(2*h)^2*f₂+(2*h)^3*f₃)
      +(1/3)*(f₀+(3*h)*f₁+(3*h)^2*f₂+(3*h)^3*f₃) = f₁*h := by ring
  rw [hx, mul_div_cancel_right₀ _ h0]

theorem joint_phase_arithmetic (p r k x h u : ℚ) (hp : p = r-k/2) :
    - (p+k)*x + p*(x+h) + k*(x+u) = r*h + k*(u-h/2) := by
  rw [hp]
  ring

theorem fourth_order_global_cost :
    (4:ℚ)+(22/15)/2-547/32 < -12 ∧ -(12:ℚ)+4+4+6/5 = -14/5 := by norm_num

theorem full_time_window :
    (41:ℚ)/60 < 7/10 ∧
    (1:ℚ)-7/10+1/5 = 1/2 ∧
    (2:ℚ)-7/10 = 13/10 := by norm_num

theorem full_time_total_physical_prices :
    -(12:ℚ)/5 + 4*(1/2)+13/10 = 9/10 ∧
    -(12:ℚ)/5 +4*(1/2)+13/10 - 41/60 = 13/60 ∧
    -(12:ℚ)/5 +2*(4/5)+2*(1/2)+13/10 - 41/60 = 49/60 := by norm_num

theorem full_time_sharp_gain :
    (49:ℚ)/60-43/100 = 29/75 ∧ (43:ℚ)/100-2/5 = 3/100 := by norm_num

#print axioms fourth_order_reference
#print axioms joint_phase_arithmetic
#print axioms fourth_order_global_cost
#print axioms full_time_window
#print axioms full_time_total_physical_prices
#print axioms full_time_sharp_gain

end D06FullTimeDenseE14
