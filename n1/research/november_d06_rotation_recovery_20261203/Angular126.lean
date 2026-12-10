import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06R126Angular

theorem young_split (x y : ℝ) :
    (x+y)^2 ≤ (28/25:ℝ)*x^2 + (28/3:ℝ)*y^2 := by
  nlinarith [sq_nonneg ((3:ℝ)*x-25*y)]

theorem integration_margin :
    (995/1000:ℝ)*(99/100) - 4*((1/2)*(28/25)*(101/100)^2)*(43/100)
      > 1/500 := by norm_num

theorem complex_margin :
    (1/2:ℝ)*(28/3)*16*(104/100)^2+64 < 145 := by norm_num

theorem radius_prices :
    (145:ℝ)*(199/10)^2 = 5742145/100 ∧
    (8:ℝ)*(199/10) = 1592/10 := by norm_num

theorem cap_margin :
    ((5742145/100:ℝ)+(1592/10))* (605/100000000) < 349/1000 := by norm_num

/-- Rational certified upper bounds for exp(.188), e and exp(.35) are checked by Python Taylor tails. -/
theorem mark_margins :
    (301/100:ℝ)*(1207/1000) < 364/100 ∧
    2*(364/100:ℝ)*(271829/100000)/(199/10) < 995/1000 ∧
    (7/10:ℝ)*(142/100) < 1 := by norm_num

theorem separate_budget {A Q W : ℝ} (hW : 0 ≤ W)
    (hA : A ≤ Q) (hQ : Q ≤ (605/100000000:ℝ)*W) :
    (5742145/100:ℝ)*A + (1592/10:ℝ)*Q ≤ (349/1000:ℝ)*W := by
  have h1 := mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 5742145/100)
  have h2 := mul_le_mul_of_nonneg_left hQ (by norm_num : (0:ℝ) ≤ (5742145/100)+(1592/10))
  have h3 := mul_le_mul_of_nonneg_right (le_of_lt cap_margin) hW
  linarith

#print axioms young_split
#print axioms integration_margin
#print axioms complex_margin
#print axioms radius_prices
#print axioms cap_margin
#print axioms mark_margins
#print axioms separate_budget
end D06R126Angular
