import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace WardMiddle130

/-- Finite scalar representative of the actual transported clover identity. -/
theorem tFsubL (a ap am : ℝ) :
    (ap + a) / 2 - (ap + am - 2*a) / 4 = a + (ap-am)/4 := by ring

/-- Unshifted electric A⋅B contains no mixed ± cut term. -/
theorem avgMulDiff (ep em : ℝ) :
    ((ep+em)/2)*((ep-em)/2) = (ep^2-em^2)/4 := by ring

/-- Exact cancellation of both ordered electric terms in Jnew diagonal. -/
theorem cancelElectricCross (f fp mag : ℝ) :
    -((fp+f)/2)*f + (2*f*fp + 2*mag)/4 = -f^2/2+mag/2 := by ring

/-- Componentwise parallelogram identity; summing gives the transported norm price. -/
theorem jensenPair (x y : ℝ) : ((x+y)/2)^2 = (x^2+y^2)/2-(x-y)^2/4 := by ring

/-- Scalar temporal averaging before and after the local clover mean. -/
theorem avgScalarSplit (x xp xm : ℝ) :
    ((xp + x)/2 + (x+xm)/2)/2-x = (xp+xm-2*x)/4 := by ring

/-- Weighted middle-band extra two external temporal differences buy W²;
    h need not be comparable to W. -/
theorem middleTimeExtra (w h h0 K : ℝ) (hh : 0 ≤ h)
    (hbound : h ≤ h0) (hk : 0 ≤ K) (hweight : K * (w^2+h^2) ≤ w^2) :
    K*h^4 ≤ w^2*h0^2 := by
  have h0nonneg : 0 ≤ h0 := le_trans hh hbound
  have h1 : K*h^2 ≤ w^2 := by nlinarith [mul_nonneg hk (sq_nonneg w)]
  have h2 : h^2 ≤ h0^2 := by nlinarith
  calc
    K*h^4 = (K*h^2)*h^2 := by ring
    _ ≤ w^2 * h^2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg h)
    _ ≤ w^2 * h0^2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg w)

/-- For a true positive common spectral measure, three spatial terms and a
    residual may be combined by the ordinary finite square inequality. -/
theorem fourTerms (a b c d : ℝ) : (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (a-d),
    sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (c-d)]

end WardMiddle130
#print axioms WardMiddle130.tFsubL
#print axioms WardMiddle130.avgMulDiff
#print axioms WardMiddle130.cancelElectricCross
#print axioms WardMiddle130.jensenPair
#print axioms WardMiddle130.avgScalarSplit
#print axioms WardMiddle130.middleTimeExtra
#print axioms WardMiddle130.fourTerms
