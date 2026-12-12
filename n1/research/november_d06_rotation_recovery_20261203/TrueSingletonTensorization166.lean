import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite projection-bound algebra only. No conditional-probability formalization. -/
namespace D06TrueSingletonTensorization166

theorem two_child_variance (v p q rho : ℚ) (h : p+q ≤ (1+rho)*v) :
    (1-rho)*v ≤ (v-p)+(v-q) := by linarith

theorem two_weight_price (left right shared : ℚ) :
    left + right + 2*shared = (left+right+shared)+shared := by ring

theorem micro_macro_trade :
    (10 : ℚ)/2 = 5 ∧ 10/2-2 = (3 : ℚ) ∧ (4 : ℚ)*10 = 40 := by norm_num

theorem perturbative_movement (exact approx k : ℚ) (h : exact ≤ approx) :
    k - approx ≤ k - exact := by linarith

#print axioms two_child_variance
#print axioms two_weight_price
#print axioms micro_macro_trade
#print axioms perturbative_movement

end D06TrueSingletonTensorization166
