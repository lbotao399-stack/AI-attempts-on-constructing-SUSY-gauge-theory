import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace D06WardMagneticReview131

-- New midpoint Hermitian part uses b+b*, not the site a+a*.
theorem midpoint_pair (q x y v w : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (x+y)^2+(v-w)^2 ≤ 2*(x^2+v^2+(y^2+w^2)/q) := by
  have hsum : 0 ≤ y^2+w^2 := by positivity
  have hqsum : (y^2+w^2) ≤ (y^2+w^2)/q := by
    apply (le_div_iff₀ hq).2
    exact mul_le_of_le_one_right hsum hq1
  nlinarith [sq_nonneg (x-y),sq_nonneg (v+w)]

-- Hard denominator bound, retained explicitly on every positive thermal pair.
theorem pair_denominator (q z c : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hc : 0 < c) (hc1 : c ≤ 1/2) (hz : c ≤ z) :
    c/2 ≤ (1-q)^2+q*z := by
  have h := mul_le_mul_of_nonneg_left hz hq
  by_cases hhalf : 1/2 ≤ q
  · have hqz := mul_le_mul_of_nonneg_right hhalf (le_of_lt hc)
    nlinarith [sq_nonneg (1-q)]
  · have hh : 0 ≤ (1-q-1/2)*(1-q+1/2) := by
      apply mul_nonneg <;> linarith
    nlinarith

-- Factor sign from exact removal of the ordered electric cross twice.
theorem electric_cancellation (spatialSum electricCross magneticCross cubic : ℝ)
    (h : spatialSum + electricCross/2 =
      (2*electricCross+2*magneticCross)/4+cubic/2) :
    cubic/2 = spatialSum-magneticCross/2 := by linarith

#print axioms midpoint_pair
#print axioms pair_denominator
#print axioms electric_cancellation
end D06WardMagneticReview131
