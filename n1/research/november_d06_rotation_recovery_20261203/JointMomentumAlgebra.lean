import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Finite algebra for the soft continuum momentum profile only.
The actual transfer, limiting law and momentum disintegration are analytic. -/
namespace D06JointMomentum

theorem prolatePolynomial (x y s : ℚ) :
  (x^2-y^2)^2+(x^2+y^2-2*s^2)^2 =
    2*x^4-4*x^2*s^2+2*y^4-4*y^2*s^2+4*s^4 := by ring

theorem angularPrimitive (x s : ℚ) :
 (4*s*x^4-8*s^3*x^2+(92/15:ℚ)*s^5) =
  16*s*(x^4/4-s^2*x^2/2+(23/60:ℚ)*s^4) := by ring

theorem softProfile (s : ℚ) :
  (1-s^5)/20-s^2*(1-s^3)/6+(23/60:ℚ)*s^4*(1-s)
  = (1/20:ℚ)-s^2/6+(23/60:ℚ)*s^4-(4/15:ℚ)*s^5 := by ring

theorem profileBoundary :
  (1/20:ℚ)-1/6+23/60-4/15=0 := by norm_num

theorem integratedMass :
  (3/2:ℚ)*(1/60-1/30+23/420-1/30) = 1/140 := by norm_num

#print axioms prolatePolynomial
#print axioms angularPrimitive
#print axioms softProfile
#print axioms profileBoundary
#print axioms integratedMass
end D06JointMomentum
