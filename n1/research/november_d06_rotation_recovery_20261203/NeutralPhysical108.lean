import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite algebra used by the Wilson seam bounds. This does not prove the
Wilson mass response, Maxwell limit, SU(2) convolution limit, or D06. -/
namespace D06.NeutralPhysical108

/-- Cauchy on the four positive quaternion chords in a unit cylinder. -/
theorem squareRim (a b c d mismatch : ℝ) (h0 : 0 ≤ mismatch)
    (h : mismatch ≤ a+b+c+d) :
    mismatch^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  have hs : mismatch^2 ≤ (a+b+c+d)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (a+b+c+d)+mismatch by linarith)]
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

/-- Deterministic trace-zero rim cost with perimeter 4r and w layers. -/
theorem coherentCost (r w E : ℝ) (hr : 0 < r) (hw : 0 < w)
    (h : 2 ≤ 2*(4*r)*w*E) : 1/(4*r*w) ≤ E := by
  apply (div_le_iff₀ (by positivity : 0 < 4*r*w)).mpr
  linarith

/-- Unnormalized weighted kernel features 0 and 1 already force strict
Cauchy at two different radii; independent remaining features cannot remove
this wedge contribution. -/
theorem twoFeatureGap (x y c : ℝ) (hc : 0 < c) (hx : x ≠ y) :
    (1+c*x*y)^2 < (1+c*x^2)*(1+c*y^2) := by
  have hg : 0 < c*(x-y)^2 := mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))
  nlinarith

/-- A weighted Jensen identity in two blocks, for the packing average. -/
theorem blockVariance (s x y p : ℝ) :
    s*(x-p)^2+(1-s)*(y-p)^2-(s*x+(1-s)*y-p)^2 =
    s*(1-s)*(x-y)^2 := by ring

#print axioms squareRim
#print axioms coherentCost
#print axioms twoFeatureGap
#print axioms blockVariance
end D06.NeutralPhysical108
