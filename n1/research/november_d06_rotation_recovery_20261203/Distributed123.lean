import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
namespace D06R123Distributed
theorem square_incidence : (1:ℚ) + 20/16 = 9/4 := by norm_num
theorem bridge_incidence (x y:ℝ) : (9/4:ℝ)*(x^2+y^2)+(1/2)*x*y ≤ (5/2)*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
theorem pair_cost : (501/1000:ℚ)*(5/2)<126/100 := by norm_num
theorem lone_cost : (501/1000:ℚ)*(9/4)<113/100 := by norm_num
theorem admissible_angles : (16/100:ℚ)/(113/100) < 15/100 ∧ (16/100:ℚ)/(126/100) < 13/100 := by norm_num
theorem actual_family_price (L:ℝ) (hl:19901/10000<L) :
    3/8<(8:ℝ)*(47/2000)*L+2*(47/2000)^2/(126/100) := by linarith
theorem earlier_two_certificate (L:ℝ) (hu:L<19902/10000) :
    (8:ℝ)*(47/2000)*L+2*(47/2000)^2/(301/100)<3/8 := by linarith
#print axioms square_incidence
#print axioms bridge_incidence
#print axioms pair_cost
#print axioms lone_cost
#print axioms admissible_angles
#print axioms actual_family_price
#print axioms earlier_two_certificate
end D06R123Distributed
