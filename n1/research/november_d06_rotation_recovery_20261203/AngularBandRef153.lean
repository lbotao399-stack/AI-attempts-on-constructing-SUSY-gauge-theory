import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Defs

/-! Finite algebra for the referee's sparse reciprocal-plane corollary.
The physical Fourier cap and counting assumptions are not proved here. -/
namespace D06AngularBandRef153

theorem quarticNullPlane (s t : ℚ) :
  2*(s^4+t^4+(s+t)^4)-(s^2+t^2+(s+t)^2)^2=0 := by ring

theorem rankTwoQuarticPrice (a P K : ℚ) (ha : a ≠ 0) (hp : P ≠ 0) :
  (P*K)^2*K^4/(a^2*P^4)=K^6/(a*P)^2 := by
  field_simp

theorem rankTwoSixthPrice (a P K : ℚ) (ha : a ≠ 0) (hp : P ≠ 0) :
  (P*K)^2*K^6/(a^2*P^4)=K^8/(a*P)^2 := by
  field_simp

#print axioms quarticNullPlane
#print axioms rankTwoQuarticPrice
#print axioms rankTwoSixthPrice
end D06AngularBandRef153
