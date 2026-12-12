import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/- Finite Wick, resolvent and price arithmetic only. -/
namespace D06FlatSchurSource167

theorem centered_square (x y v : ℚ) :
    (x+y)^2-(y^2+v) = x^2-v+2*x*y := by ring

theorem nonnegative_slot_le (x y d : ℚ) (hy : 0 ≤ y) (h : x+y ≤ d) :
    x ≤ d := by linarith

theorem source_rank_price :
    -(2 : ℚ)/5 + 2*(4/3) = 34/15 ∧ -(2 : ℚ)/5 + 8 = 38/5 := by
  norm_num

theorem terminal_comparator_price :
    -(2 : ℚ)/5 + 2*(2/3) = 14/15 ∧ (1 : ℚ)/5 < 2/3 := by
  norm_num

#print axioms centered_square
#print axioms nonnegative_slot_le
#print axioms source_rank_price
#print axioms terminal_comparator_price

end D06FlatSchurSource167
