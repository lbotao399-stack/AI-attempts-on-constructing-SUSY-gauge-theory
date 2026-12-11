import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Defs

/- Finite polynomial identities in the two-point spectral supplier. They do not
   formalize the Wilson measure, an infinite-volume bound, or Ward transfer. -/
namespace D06AngularBand153
open scoped BigOperators

/-- A=E p₁⁴ and B=E p₁²p₂² for an invariant finite measure. The expression
    below is precisely the signed angular derivative of (p·x)^4 / 24
    after removal of odd/spurious monomials by the proper-group average. -/
theorem orbit_torque (A B i j k l : ℚ) :
 (i*(A*j^3+3*B*j*(i^2+k^2+l^2))-
  j*(A*i^3+3*B*i*(j^2+k^2+l^2)))/6 =
 (A-3*B)*(i*j^3-j*i^3)/6 := by ring

/-- The invariant quartic has only one spherical-traceless direction. Here U is
    sum of fourth powers and W is sum over the six pairwise square products. -/
theorem quartic_channel (alpha gamma U W : ℚ) (trace0 : 12*alpha+6*gamma=0) :
 alpha*U+gamma*W=(2*alpha)*(U-(U+2*W)/2):=by
 have h : gamma = -2*alpha := by linarith
 rw [h]; ring

/-- Sampled fourth harmonic in terms of the two axis Hessian variances. -/
theorem hessian_contrast (A B : ℚ) :
 4*A-(4*A+12*B)/2=2*(A-3*B) := by ring

/-- In the plane fixture, 3 planes supply each pure fourth moment and one
    supplies a mixed fourth moment. The continuum disk has pure = 3 mixed. -/
theorem plane_nonzero (u : ℚ) (hu : 0 < u) :
 0 < (3*(3*u)-3*u) := by linarith

/-- Exact physical rescaling for N=m², a=1/m, latent amplitude 1/N. -/
theorem critical_sheet_scale (m inv : ℚ) (h : m*inv=1) :
 m^2 * inv^4 = inv^2 := by
 calc
  _ = (m*inv)^2 * inv^2 := by ring
  _ = _ := by rw [h]; ring
#print axioms orbit_torque
#print axioms quartic_channel
#print axioms hessian_contrast
#print axioms plane_nonzero
#print axioms critical_sheet_scale
end D06AngularBand153
