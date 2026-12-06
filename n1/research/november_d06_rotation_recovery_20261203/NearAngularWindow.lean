import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
namespace NearAngularWindow
theorem near_window_price (a T M : ℝ) (ha : a ≠ 0) :
    (a^2)⁻¹ * (a*T)^4 * M = a^2 * T^4 * M := by
  field_simp
theorem axis_diagonal (c : ℝ) :
    (2*c^2-1)+3-4*c=2*(1-c)^2 := by ring
theorem shell_moments_two : (2+16*(1/2:ℚ)^2 : ℚ) = 6 ∧ (4+8:ℚ)/2=6 := by norm_num
theorem shell_moments_four : (2+16*(1/2:ℚ)^4 : ℚ) = 3 ∧ (4+8:ℚ)/4=3 := by norm_num
theorem shell_moments_six : (2+16*(1/2:ℚ)^6 : ℚ) = 9/4 ∧ (4+8:ℚ)/8=3/2 := by norm_num
theorem shell_six_gap : (9/4:ℚ)-3/2=3/4 := by norm_num
#print axioms near_window_price
#print axioms axis_diagonal
#print axioms shell_moments_two
#print axioms shell_moments_four
#print axioms shell_moments_six
#print axioms shell_six_gap
end NearAngularWindow
