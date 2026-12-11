import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs
namespace D06PuncturedBand154
theorem band_exponent (g : ℚ) : -2+g+(8+g)/5=(6*g-2)/5 := by ring
theorem standard_first_threshold (g : ℚ) :
    0 < -2+g+(8+g)/5 ↔ (1:ℚ)/3 < g := by constructor <;> intro h <;> linarith
theorem alternating_first_threshold (s : ℚ) :
    0 < -2+s/2+(8+s/2)/5 ↔ (2:ℚ)/3 < s := by constructor <;> intro h <;> linarith
#print axioms band_exponent
#print axioms standard_first_threshold
#print axioms alternating_first_threshold
end D06PuncturedBand154
