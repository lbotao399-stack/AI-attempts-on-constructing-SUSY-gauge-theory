import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06ShortRareSuffix168

theorem rare_horizon_price (xi : ℚ) (h : xi < 1/16) :
    (1 : ℚ)/10 < ((9 : ℚ)/16-(1/10+xi))/4 := by linarith

theorem centered_square_joint_fourth (a b : ℚ) :
    60*a^4+24*a^2*b^2+60*b^4
      = 12*(a^2+b^2)^2+48*(a^4+b^4) := by ring

theorem occurrence_union_step (union before now : ℚ) (h : union ≤ before + now)
    (p : ℚ) (hn : now ≤ p) : union ≤ before + p := by linarith

#print axioms rare_horizon_price
#print axioms centered_square_joint_fourth
#print axioms occurrence_union_step

end D06ShortRareSuffix168
