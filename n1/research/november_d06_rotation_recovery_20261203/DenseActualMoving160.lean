import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06DenseActualMoving160

theorem near_far_error (tv tv' loc loc' step : ℚ)
    (hb : tv' ≤ tv) (hl : loc' ≤ loc + step) :
    tv' + loc' ≤ tv + loc + step := by linarith

theorem derivative_far_budget (τ : ℚ) (hτ : τ < 8/15) :
    547/32 - 10 - τ/2 > 6 ∧ 547/32 - 12 - 3*τ/2 > 0 := by
  constructor <;> linarith

theorem dense_far_price : (6:ℚ)-4-6/5=4/5 := by norm_num

theorem feasible_smooth (τ ℓ : ℚ) (hτ : 0 < τ) (_ : τ < ℓ)
    (hℓ : 4*ℓ+τ/2 < 12/5) :
    12/5-4*ℓ-τ/2 > 0 ∧ 8/5-2*ℓ-τ/2 > 0 := by
  have : τ < 8/15 := by linarith
  constructor <;> linarith

theorem dense_half_time_prices :
    (21:ℚ)/40 - 1/2=1/40 ∧
    12/5-4*(21/40:ℚ)-1/4=1/20 ∧ 8/5-2*(21/40:ℚ)-1/4=3/10 := by norm_num

#print axioms near_far_error
#print axioms derivative_far_budget
#print axioms dense_far_price
#print axioms feasible_smooth
#print axioms dense_half_time_prices
end D06DenseActualMoving160
