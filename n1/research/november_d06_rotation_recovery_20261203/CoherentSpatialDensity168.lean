import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

namespace CoherentSpatialDensity168

theorem gaugeMarkRate : (15 : ℚ) / 16 * (3 / 20) * 4 = 9 / 16 := by norm_num

theorem heldCertificate : (3 : ℚ) / 20 ≤ 9 / 50 := by norm_num

theorem unionSlack : (9 : ℚ) / 16 - 4 * (1 / 8) = 1 / 16 := by norm_num

theorem boxPrice : (1 : ℚ) / 5 - 4 * (1 / 8) = -(3 / 10) := by norm_num

theorem gradientPrice : (1 : ℚ) / 5 - 2 / 3 = -(7 / 15) := by norm_num

theorem boundedMarkTerm (x m : ℚ) : x ^ 2 ≤ 2 * m ^ 2 + 2 * (x - m) ^ 2 := by
  nlinarith [sq_nonneg (x - 2 * m)]

theorem copyCutImproves (l r c : ℕ) (hc : 0 < c) :
    min (2*l) (2*r) < l+r+c := by
  rcases le_total l r with h | h
  · exact lt_of_le_of_lt (min_le_left _ _) (by omega)
  · exact lt_of_le_of_lt (min_le_right _ _) (by omega)

#print axioms gaugeMarkRate
#print axioms heldCertificate
#print axioms unionSlack
#print axioms boxPrice
#print axioms gradientPrice
#print axioms boundedMarkTerm
#print axioms copyCutImproves

end CoherentSpatialDensity168
