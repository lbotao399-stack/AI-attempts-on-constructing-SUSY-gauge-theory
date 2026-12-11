import Mathlib.Algebra.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06ProjectorDerivative144
section NC
variable {R : Type*} [Ring R]

/-- The noncommutative derivative can be regrouped with the two complementary
contractions. B* is represented by bstar; no commutation assumptions. -/
theorem derivativeProjector (b bstar rb db dbstar : R) :
    dbstar*rb*b + bstar*rb*db -
      bstar*rb*(db*bstar + b*dbstar)*rb*b =
    (1-bstar*rb*b)*dbstar*rb*b +
      bstar*rb*db*(1-bstar*rb*b) := by noncomm_ring

/-- Connection correction for the complement reverses sign. -/
theorem complementComm (g q : R) : g*(1-q) - (1-q)*g = -(g*q-q*g) := by
  noncomm_ring
end NC

/-- Summing squared vector contributions incurs a fixed factor, not dimension. -/
theorem twoComponents (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by
  nlinarith [sq_nonneg (x-y)]

/-- The squared product-rule price has the claimed two powers and cross. -/
theorem sourcePowers (b h : ℝ) : (b*h+h^2)^2 = b^2*h^2+2*b*h^3+h^4 := by ring

#print axioms derivativeProjector
#print axioms complementComm
#print axioms twoComponents
#print axioms sourcePowers
end D06ProjectorDerivative144
