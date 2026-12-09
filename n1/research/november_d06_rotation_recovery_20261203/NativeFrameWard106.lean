import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace D06.NativeFrameWard106

-- S³ local cap estimate: lower density × lower height × volume implies the cubed inverse scale.
theorem local_cap_ratio (m z peak a b c t : ℝ) (ht : 0 < t)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hpeak : peak ≤ c*m) (hmass : a*b*t^3*m ≤ z) :
    peak ≤ (c/(a*b*t^3))*z := by
  have hz : 0 < a*b*t^3 := by positivity
  calc peak ≤ c*m := hpeak
       _ = (c/(a*b*t^3))*(a*b*t^3*m) := by field_simp
       _ ≤ (c/(a*b*t^3))*z := mul_le_mul_of_nonneg_left hmass (by positivity)

-- One active-link scalar component: full product rule, including drift and quartic.
theorem native_component (dJ h β dE J Jw dO O : ℝ)
    (hWard : dJ*O + J*dO + (-2*h)*J*O + J*(-β*dE-Jw)*O = 0) :
    (dJ + J*(-2*h - β*dE - Jw))*O = -J*dO := by linarith only [hWard]

#print axioms local_cap_ratio
#print axioms native_component
end D06.NativeFrameWard106
