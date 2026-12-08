import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace CenterForceAlgebra

-- High-temperature expansion coefficient, with the parity label abstracted.
theorem ht_coefficient_nonnegative {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (label : ι → κ) (t : ι → ℝ)
    (target : κ) (ht : ∀ i ∈ s, 0 ≤ t i) :
    0 ≤ ∑ i ∈ s, if label i = target then t i else 0 := by
  apply Finset.sum_nonneg
  intro i hi
  split
  · exact ht i hi
  · exact le_rfl

theorem ht_product_nonnegative {ι : Type*}
    (s : Finset ι) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) :
    0 ≤ ∏ i ∈ s, t i := Finset.prod_nonneg ht

-- Exact tilt by (1+t χ) for χ²=1, in normalized expectation variables.
theorem tilt_denominator (m t : ℝ) (hm : 0 ≤ m) (ht : 0 ≤ t) :
    0 < 1+m*t := by
  have h : 0 ≤ m*t := mul_nonneg hm ht
  linarith

theorem positive_tilt_lower (m t : ℝ) (hm : 0 ≤ m)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t ≤ (m+t)/(1+m*t) := by
  apply (le_div_iff₀ (tilt_denominator m t hm ht)).2
  have h : 0 ≤ m*(1-t)*(1+t) := by positivity
  nlinarith

theorem positive_tilt_upper (m t : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (m+t)/(1+m*t) ≤ 1 := by
  apply (div_le_iff₀ (tilt_denominator m t hm ht)).2
  have h : 0 ≤ (1-m)*(1-t) := mul_nonneg (sub_nonneg.mpr hm') (sub_nonneg.mpr ht')
  nlinarith

theorem log_ratio_upper (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Real.log (a/b) ≤ (a-b)/b := by
  calc
    Real.log (a/b) ≤ a/b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    _ = (a-b)/b := by field_simp

-- Center sign change leaves adjoint transport unchanged, and flips a
-- fundamental plaquette word exactly when its binary sign product is -1.
theorem sign_word_four (a b c d x : ℝ) :
    (a*b*c*d)*x = a*(b*(c*(d*x))) := by ring

theorem sign_trace_difference (x s : ℝ) (hs : s = 1 ∨ s = -1) :
    |s*x-x| ≤ 2*|x| := by
  rcases hs with h|h
  · rw [h, one_mul, sub_self, abs_zero]
    positivity
  · rw [h]
    have he : (-1 : ℝ)*x-x = (-2)*x := by ring
    rw [he, abs_mul]
    norm_num

-- Trace-pairing finite Cauchy bound for real-entry (or real-imaginary
-- concatenated) vectors, prior to an outer expectation.
theorem frobenius_pairing {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    (∑ i ∈ s, f i*g i)^2 ≤ (∑ i ∈ s, (f i)^2)*(∑ i ∈ s, (g i)^2) := by
  exact Finset.sum_mul_sq_le_sq_mul_sq s f g

-- For the logarithm under a linear source, the centered covariance term
-- plus the one-body contact is exactly the quotient Hessian.
theorem quotient_hessian (Z Z1 Z2 : ℝ) (hZ : Z ≠ 0) :
    Z2/Z-(Z1/Z)^2 = (Z2*Z-Z1^2)/Z^2 := by
  field_simp

-- For rationalized cosh Δ = a, sinh Δ = b (b≥0), the
-- lower/upper pressure multiplier follows without a second independence assumption.
theorem ratio_between (a b j m : ℝ) (hb : 0 ≤ b)
    (hjm : j ≤ m) (hm : m ≤ 1) :
    a+b*j ≤ a+b*m ∧ a+b*m ≤ a+b := by
  constructor
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hjm hb)
  · have h := mul_le_mul_of_nonneg_left hm hb
    simpa only [mul_one] using add_le_add (le_refl a) h

theorem two_product_le_squares (a b : ℝ) : 2*a*b ≤ a^2+b^2 := by
  nlinarith [sq_nonneg (a-b)]

#print axioms ht_coefficient_nonnegative
#print axioms ht_product_nonnegative
#print axioms tilt_denominator
#print axioms positive_tilt_lower
#print axioms positive_tilt_upper
#print axioms log_ratio_upper
#print axioms sign_word_four
#print axioms sign_trace_difference
#print axioms frobenius_pairing
#print axioms quotient_hessian
#print axioms ratio_between
#print axioms two_product_le_squares

end CenterForceAlgebra
