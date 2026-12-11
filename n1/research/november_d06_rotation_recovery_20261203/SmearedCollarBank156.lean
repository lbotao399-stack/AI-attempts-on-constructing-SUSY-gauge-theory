import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06SmearedCollarBank156

theorem fourthDifferenceZero (x d : ℚ) :
    (1 : ℚ) - 4 + 6 - 4 + 1 = 0 ∧
    x - 4*(x+d) + 6*(x+2*d) - 4*(x+3*d) + (x+4*d) = 0 ∧
    x^2 - 4*(x+d)^2 + 6*(x+2*d)^2 - 4*(x+3*d)^2 + (x+4*d)^2 = 0 ∧
    x^3 - 4*(x+d)^3 + 6*(x+2*d)^3 - 4*(x+3*d)^3 + (x+4*d)^3 = 0 := by
  constructor
  · norm_num
  constructor
  · ring
  constructor <;> ring

theorem fourthDifferenceFourth (x d : ℚ) :
    x^4 - 4*(x+d)^4 + 6*(x+2*d)^4 - 4*(x+3*d)^4 + (x+4*d)^4 = 24*d^4 := by
  ring

theorem twoBankExchange (a b c d : ℚ) :
    (b-a)*(c-d)/2 = -((a-b)*(c-d)/2) ∧
    (b-a)*(d-c)/2 = (a-b)*(c-d)/2 := by
  constructor <;> ring

theorem threeColorWickCoefficient (p : ℚ) :
    (3 * 2 : ℚ) * (4*p)^2 / 8^2 = (3/2)*p^2 := by
  ring

theorem momentBudgetExponent (eta : ℚ) :
    (1/2 - 4*(1/8-eta))*(2/5) = 8*eta/5 := by
  ring

theorem bankInformationExponent (eta : ℚ) :
    (1/2 - 4*(1/8-eta))*(2/3) = 8*eta/3 := by
  ring

theorem compactTailBudget (eta : ℚ) (h : 0 ≤ eta) :
    (6*(1/8-eta)-4*(1/4)) ≤ (4*(1/8-eta)-1/2) := by
  linarith

theorem degreeFourExpense (p : ℚ) :
    p * (p * p * p) = p^4 ∧ (p^3)^2 = p^6 := by
  constructor <;> ring

#print axioms fourthDifferenceZero
#print axioms fourthDifferenceFourth
#print axioms twoBankExchange
#print axioms threeColorWickCoefficient
#print axioms momentBudgetExponent
#print axioms bankInformationExponent
#print axioms compactTailBudget
#print axioms degreeFourExpense

end D06SmearedCollarBank156
