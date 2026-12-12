import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CommutingStrip161

theorem stripChordSquared {b j m : ℚ}
    (hb : 0 < b) (hj : 0 ≤ j)
    (hm : 0 ≤ m) (hshort : m ≤ j/(2*b)) (hlong : m ≤ 2) :
    m^2 ≤ j/b := by
  have ht : 0 ≤ j/(2*b) := by positivity
  have hs := mul_le_mul hlong hshort hm (by norm_num : (0 : ℚ) ≤ 2)
  have hprice : 2 * (j/(2*b)) = j/b := by
    ring_nf
  rw [hprice] at hs
  nlinarith only [hs]

theorem torusCorner (b n : ℚ) :
    -b*n*(n-1) - b*(n-1) = b-b*n^2 := by ring

theorem adjointRemainderGuard :
    (1/2 : ℚ)^4/36 - (1/2)^6/1080 > 1/600 := by norm_num

end CommutingStrip161

#print axioms CommutingStrip161.stripChordSquared
#print axioms CommutingStrip161.torusCorner
#print axioms CommutingStrip161.adjointRemainderGuard
