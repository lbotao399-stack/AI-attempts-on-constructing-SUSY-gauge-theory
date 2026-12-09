import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-! R94 finite inequalities and exponent arithmetic only. -/
namespace D06R94Strip

theorem cubeEndpointSame (r s : ℝ) (hs : 0 ≤ s) (hrs : s ≤ r) :
    (r-s)^3 ≤ r^3-s^3 := by
  have h : 0 ≤ 3*r*s*(r-s) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hs) (sub_nonneg.mpr hrs)
  nlinarith [mul_nonneg (show 0 ≤ r by linarith) (mul_nonneg hs (sub_nonneg.mpr hrs))]

theorem cubeEndpointOpposite (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (r+s)^3 ≤ 4*(r^3+s^3) := by
  have h : 0 ≤ 3*(r+s)*(r-s)^2 := by positivity
  nlinarith

theorem cubeConvexIdentity (u v l : ℝ) :
    l*u^3+(1-l)*v^3-(l*u+(1-l)*v)^3 =
      l*(1-l)*(u-v)^2*((1+l)*u+(2-l)*v) := by ring

theorem cubeConvex (u v l : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : 0 ≤ l) (hl' : l ≤ 1) :
    (l*u+(1-l)*v)^3 ≤ l*u^3+(1-l)*v^3 := by
  have h : 0 ≤ l*(1-l)*(u-v)^2*((1+l)*u+(2-l)*v) :=
    mul_nonneg (mul_nonneg (mul_nonneg hl (sub_nonneg.mpr hl')) (sq_nonneg _))
      (add_nonneg (mul_nonneg (by linarith) hu) (mul_nonneg (by linarith) hv))
  rw [← cubeConvexIdentity] at h
  linarith

theorem reflectedPowerStep (d c e : ℝ) (h : d ≤ 16*(2*c-2*e)) (he : -e ≤ 0) :
    d ≤ 32*c := by linarith

theorem stripExponents :
    (2+(2:ℚ)*(5/6)=11/3) ∧
    (1-(11/3:ℚ)*(4/15)=1/45) ∧ (2*(4/15:ℚ)=8/15) ∧
    (3*(1/45:ℚ)+7/15=8/15) ∧ (1-(7/15:ℚ)=8/15) ∧
    (1-(11/3:ℚ)*(9/34)=1/34) ∧ (2*(9/34:ℚ)=9/17) ∧
    (2*(1/34:ℚ)+8/17=9/17) ∧ (1-(8/17:ℚ)=9/17) ∧
    ((9/17:ℚ)+1/2=35/34) ∧ ((35/34:ℚ)-7/15=287/510) ∧
    (4*(7/60:ℚ)=7/15) := by norm_num

theorem combinedGrowthExample :
    (3/25:ℚ)*(4+1/8) < 1/2 ∧
    (3/25:ℚ)*(5-1/8) < 1-2/8 ∧
    (1-(7/8:ℚ))=1/8 := by norm_num

#print axioms combinedGrowthExample
#print axioms cubeEndpointSame
#print axioms cubeEndpointOpposite
#print axioms cubeConvexIdentity
#print axioms cubeConvex
#print axioms reflectedPowerStep
#print axioms stripExponents
end D06R94Strip
