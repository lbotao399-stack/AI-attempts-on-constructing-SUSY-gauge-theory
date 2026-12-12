import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RawTreeTypical164

theorem radialQuartic (t : ℚ) :
    ((t^4 - 6*t^2 + 3) - 3) / 24 = t^4/24 - t^2/4 := by ring

theorem quadraticRetuneCancels (b t : ℚ) :
    (b*(2*t)^2 + (2*t)^4/24) - 4*(b*t^2+t^4/24) = t^4/2 := by ring

theorem tangentQuadraticCancels (h t : ℚ) :
    h*(2*t)^2 - 4*(h*t^2) = 0 := by ring

theorem antipodalThreshold :
    (3 : ℚ)*(1/6) = 1/2 ∧ 32*((1/6 : ℚ)^2/128) = (1/6 : ℚ)^2/4 := by norm_num

theorem enoughCenters (v a b : ℚ) (hv : 0 ≤ v) (ha : 3*v/4 ≤ a)
    (hb : b ≤ v/5) : v/2 ≤ a-b := by linarith

theorem selectMask (v j1 j2 j3 : ℚ) (h : v/2 ≤ j1+j2+j3) :
    v/6 ≤ j1 ∨ v/6 ≤ j2 ∨ v/6 ≤ j3 := by
  by_contra nh
  push Not at nh
  linarith [nh.1, nh.2.1, nh.2.2]

#print axioms radialQuartic
#print axioms quadraticRetuneCancels
#print axioms tangentQuadraticCancels
#print axioms antipodalThreshold
#print axioms enoughCenters
#print axioms selectMask
end RawTreeTypical164
