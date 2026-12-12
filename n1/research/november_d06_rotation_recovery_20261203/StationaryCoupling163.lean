import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Finite algebra and physical exponent bookkeeping for R163.
   No probability, spectral calculus, stationary Wilson coupling or continuum claim. -/
namespace D06.StationaryCoupling163

theorem mixed_increment (same oldNew newOld : ℚ) :
    same - oldNew - newOld + same = (same - oldNew) + (same - newOld) := by
  ring

theorem derivative_to_pairing (x y d r : ℚ) (h : x + y = 2 * d) (ht : r = -(x + y)) :
    r = -2 * d := by linarith

theorem nonreversible_mass_check :
    (3 : ℚ) / 4 * (1 / 4) = (1 / 4) * (3 / 4) ∧
    (3 : ℚ) / 8 * 0 < (1 / 8) * (1 / 4) := by norm_num

theorem nonreversible_crossterm :
    ((1 : ℚ) / 2 + 1) * (1 / 2) / 2 = 3 / 8 ∧
    ((1 : ℚ) / 2) * (1 / 2) ≠ 1 * (1 / 2) := by norm_num

theorem cauchy_bound_exact : ((3 : ℚ) / 8)^2 < (1 / 2) * 1 := by
  norm_num

theorem dyadic_decay_factors :
    (0 : ℚ) < 1 / 4 ∧ (1 : ℚ) / 4 < 1 / 2 ∧ (1 : ℚ) / 2 < 1 := by
  norm_num

theorem squared_retention_pays :
    -(2 : ℚ) / 5 + 2 * ((4 / 3) / 4) = 4 / 15 ∧
    -(2 : ℚ) / 5 + 2 * 1 = 8 / 5 ∧
    -(2 : ℚ) / 5 + 2 * ((4 / 3) / 2) = 14 / 15 := by
  norm_num

theorem price_mismatch_borderline :
    -(2 : ℚ) / 5 + 2 * (1 / 5) = 0 := by norm_num

#print axioms mixed_increment
#print axioms derivative_to_pairing
#print axioms nonreversible_mass_check
#print axioms nonreversible_crossterm
#print axioms cauchy_bound_exact
#print axioms dyadic_decay_factors
#print axioms squared_retention_pays
#print axioms price_mismatch_borderline

end D06.StationaryCoupling163
