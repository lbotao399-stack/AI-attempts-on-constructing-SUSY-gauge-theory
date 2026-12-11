import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace D06PivotAlignment155

theorem lengthIdentity (r s a b : ℝ) (h : r^2-s^2=5*a+2*b) :
    (r-s)*(r+s)=5*a+2*b := by
  nlinarith only [h]

theorem radialCross (a b : ℝ) :
    (5*a+2*b)^2 ≤ 50*a^2+8*b^2 := by
  nlinarith only [sq_nonneg (5*a-2*b)]

theorem alignedDerivative (a b u v : ℝ) :
    (a*u+b*v)^2 ≤ 2*a^2*u^2+2*b^2*v^2 := by
  nlinarith only [sq_nonneg (a*u-b*v)]

theorem radiusBalance :
    4*(2:ℚ)/5-2= -2/5 ∧ (2:ℚ)/5-1<0 := by norm_num

#print axioms lengthIdentity
#print axioms radialCross
#print axioms alignedDerivative
#print axioms radiusBalance

end D06PivotAlignment155
