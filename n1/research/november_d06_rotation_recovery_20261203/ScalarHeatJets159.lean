import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace ScalarHeatJets159

/-- Shift only the output momentum in the lag decomposition. -/
theorem phased_lag_weight {R : Type*} [CommGroup R] (h k p : R) :
    (k * p)⁻¹ * (p * h) = k⁻¹ * h := by
  rw [← mul_assoc, mul_inv_rev]
  simp [mul_assoc]

/-- Two real coefficients cancel the constant slot and recover the derivative. -/
theorem centered_nodes (a b : ℚ) :
    (1/2 : ℚ) * (a + b) - (1/2) * (a - b) = b := by ring

/-- Arithmetic budget for the short heat comparison. -/
theorem pilot_exponents :
    2 * ((39/40 : ℚ) - 9/10) = 3/20 ∧
    min ((9/10 : ℚ) - 2/5) (22/5 - 4 * (39/40 : ℚ)) = 1/2 ∧
    (((2 : ℚ) - 1) * (1/2) - 2/5) / 2 = 1/20 := by norm_num

/-- R157-length heat time, with a slight change of the auxiliary r,L. -/
theorem long_exponents :
    2 * ((131/120 : ℚ) - 49/120) = 41/30 ∧
    min ((49/120 : ℚ) - 2/5) (22/5 - 4 * (131/120 : ℚ)) = 1/120 ∧
    (((50 : ℚ) - 1) * (1/120) - 2/5) / 50 = 1/6000 := by norm_num

/-- Exponents of the amplitude and Taylor remainder coincide at optimal h. -/
theorem balanced_exponents {α c n : ℚ} (hn : n ≠ 0) :
    α - (α + c) / n = (n - 1) * ((α + c) / n) - c := by
  field_simp; ring

/-- Exact H4 traces the degree four zonal correction in dimension four. -/
theorem fourth_harmonic
    (x y z w : ℚ) :
    (12*x^2 + 12*y^2 + 12*z^2 + 12*w^2)
      -(6*x^2+2*(y^2+z^2+w^2)+6*y^2+2*(x^2+z^2+w^2)
      +6*z^2+2*(x^2+y^2+w^2)+6*w^2+2*(x^2+y^2+z^2)) = 0 := by
  ring

/-- Separate second-jet price at R157 length. -/
theorem long_second_exponents :
    (((100 : ℚ) - 2) * (1/120) - (2/5)*2) / 100 = 1/6000 := by
  norm_num

theorem balanced_fixed_order_exponents {α c n j : ℚ} (hn : n ≠ 0) :
    α - j * ((α + c) / n) = (n - j) * ((α + c) / n) - c := by
  field_simp; ring

end ScalarHeatJets159
#print axioms ScalarHeatJets159.phased_lag_weight
#print axioms ScalarHeatJets159.centered_nodes
#print axioms ScalarHeatJets159.pilot_exponents
#print axioms ScalarHeatJets159.long_exponents
#print axioms ScalarHeatJets159.balanced_exponents
#print axioms ScalarHeatJets159.fourth_harmonic
#print axioms ScalarHeatJets159.long_second_exponents
#print axioms ScalarHeatJets159.balanced_fixed_order_exponents
