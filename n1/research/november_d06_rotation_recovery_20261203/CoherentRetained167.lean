import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06CoherentRetained167

/- Finite arithmetic only. No probability, manifold, or diffusion theorem. -/
theorem cap_polar_radicals :
    ((6/25+3/8)*10 : ℚ)^2 < 39 ∧
    (39 : ℚ) < ((1/2-1/32)*40/3)^2 ∧
    (5 : ℚ)^2 + 39 = 64 := by norm_num

theorem antipode_numerator (x : ℚ) (h₀ : 6/25 ≤ x) (h₁ : x ≤ 1) :
    1/2 ≤ (15/2)*x - 1 - 5*x^2 := by
  have h := mul_nonneg (sub_nonneg.mpr h₀) (sub_nonneg.mpr h₁)
  nlinarith

theorem perturbation_margins :
    (6 : ℚ)*(2/3)*(6/25)-1/100 > 1/2 ∧
    (6 : ℚ)*(2/3)*(5/36)*(1/2)-3/100 > 1/5 ∧
    (6 : ℚ)*(2/3)*(1/32)-1/100 > 1/10 := by norm_num

theorem most_stars (m : ℕ) (hm : m ≤ 6) :
    6 * m + (6 - m) ≤ 36 := by omega

theorem physical_rare_cost :
    (60 : ℚ) * (3/20) = 9 ∧
    (4 : ℚ) * (15/16)*(3/20) = 9/16 ∧
    (4 : ℚ) * (15/16)*(9/50) = 27/40 ∧
    (4 : ℚ) * ((15/16)*(45/8)) - 4 = 547/32 ∧
    (9 : ℚ)/32 > 1/5 := by norm_num

theorem lyapunov_square (a x : ℚ) : 2*a*x - x*x ≤ a*a := by
  nlinarith [sq_nonneg (a-x)]

#print axioms cap_polar_radicals
#print axioms antipode_numerator
#print axioms perturbation_margins
#print axioms most_stars
#print axioms physical_rare_cost
#print axioms lyapunov_square

end D06CoherentRetained167
