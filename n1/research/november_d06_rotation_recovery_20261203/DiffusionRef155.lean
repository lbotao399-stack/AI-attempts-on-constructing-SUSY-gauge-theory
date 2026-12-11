import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06DiffusionRef155

-- Price for the actual projection; Kp=a^(1/5), width L=a^(-11/10).
theorem growingExponent : (-(2:ℚ) + 8/5 + 2*(11/10)) - 7/4 = 1/20 := by norm_num
theorem nearPrice : (-(2:ℚ)+8/5) + 4*(1-11/10+1/5) = 0 := by norm_num
-- Exact one-step projection, pure equal-reader covariance loss, not a square-root loss.
theorem band (n band loss energy delta : ℚ) (h : n = band + loss)
    (hE : delta * loss ≤ energy) (hd : 0 < delta) : n - band ≤ energy / delta := by
  apply (le_div_iff₀ hd).2
  calc
    (n-band)*delta = delta*loss := by rw [h]; ring
    _ ≤ energy := hE
-- Tail of the periodized de Moivre representation is charged twice.
theorem badMass (u v t n : ℚ) (hv : -n ≤ v) (hu : u ≤ n)
    (ht : 0 ≤ t) : t*(u-v) ≤ t*(2*n) := by
  apply mul_le_mul_of_nonneg_left _ ht
  linarith
#print axioms band
#print axioms badMass
#print axioms growingExponent
#print axioms nearPrice
end D06DiffusionRef155
