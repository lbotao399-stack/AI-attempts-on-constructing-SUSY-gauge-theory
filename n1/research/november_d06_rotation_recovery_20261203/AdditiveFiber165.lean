import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite identities for the actual additive comparison; no analytic formalization. -/
namespace D06AdditiveFiber165

theorem squared_defect (s d f r cross : ℚ)
    (h₁ : f + cross = s) (h₂ : f + 2 * cross + r = s + d) :
    f = s + r - d := by
  linarith

theorem disjoint_cross (f br cr both k : ℚ)
    (h₁ : f + br = 0) (h₂ : br + both = cr) (h₃ : cr = -k) :
    f = both + k := by
  linarith

theorem each_conditional_mean (a b : ℚ) : a * (b-b) = 0 := by ring

theorem transfer_cross_prices :
    -(2 : ℚ)/5 + (4/3)/2 = 4/15 ∧
    -(2 : ℚ)/5 + (41/30)/2 = 17/60 := by norm_num

#print axioms squared_defect
#print axioms disjoint_cross
#print axioms each_conditional_mean
#print axioms transfer_cross_prices

end D06AdditiveFiber165
