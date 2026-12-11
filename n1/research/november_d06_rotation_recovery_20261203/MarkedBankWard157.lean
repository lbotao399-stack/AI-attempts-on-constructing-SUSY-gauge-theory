import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace D06MarkedBankWard157

/-- Algebra of the normalized derivative, with the differentiated reader retained. -/
theorem normalizedJet (a b da db z dz : ℚ) (hz : z ≠ 0) :
    ((da + db) * z - (a + b) * dz) / z^2 =
      (da * z - a * dz) / z^2 + (db - (b / z) * dz) / z := by
  field_simp
  ring

/-- Marking the finite-cutoff balance identity keeps the mixed reader. -/
theorem contactRearrangement (a b c da db dc mk : ℚ)
    (h : da = db + dc) :
    da - a * mk = (db - b * mk) + ((dc - c * mk) - (a - b - c) * mk) := by
  linarith

/-- Pointwise site variance and the Ward scale give the stated marked exponent. -/
theorem heldMarkExponent (u : ℚ) :
    (4*u - 1/2) - 11/20 = 4*u - 21/20 := by
  ring

theorem collectiveMarkExponent (eta : ℚ) :
    4*(1/12-eta)-1/2+1/6 = -4*eta := by
  ring

theorem physicalPrice (contactRadius : ℚ) :
    (-2 : ℚ) + 8*(1/5) + 4*(1+1/5-contactRadius) = 22/5 - 4*contactRadius := by
  ring

theorem radialShellPrice :
    (-2 : ℚ) + 8*(1/5) + (1-1/5) = 2/5 := by
  norm_num

#print axioms normalizedJet
#print axioms contactRearrangement
#print axioms heldMarkExponent
#print axioms collectiveMarkExponent
#print axioms physicalPrice
#print axioms radialShellPrice

end D06MarkedBankWard157
