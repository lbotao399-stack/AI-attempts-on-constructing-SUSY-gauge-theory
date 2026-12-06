import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false

theorem mixed_odds_reset (wuv w00 wu0 w0v wrv wr0 : ℝ)
    (h00 : w00 ≠ 0) (hu0 : wu0 ≠ 0) (h0v : w0v ≠ 0)
    (hrv : wrv ≠ 0) (hr0 : wr0 ≠ 0) :
    (wuv*w00/(wu0*w0v))/(wrv*w00/(wr0*w0v)) = wuv*wr0/(wu0*wrv) := by
  field_simp

theorem minorization_ratio (k Z kmax kmin q r : ℝ)
    (hmin : 0 < kmin) (hmax : 0 < kmax) (hZ : kmin ≤ Z)
    (hk : kmin ≤ k) (hq : 0 < q) (hr : 0 < r)
    (hq' : q ≤ kmax) (hr' : r ≤ kmax) :
    kmin^2/kmax^2 ≤ k*Z/(q*r) := by
  have hden : 0 < q*r := mul_pos hq hr
  have hm : q*r ≤ kmax*kmax := mul_le_mul hq' hr' (le_of_lt hr) (le_of_lt hmax)
  have hnum : kmin*kmin ≤ k*Z := mul_le_mul hk hZ (le_of_lt hmin) (le_trans (le_of_lt hmin) hk)
  apply (div_le_div_iff₀ (sq_pos_of_pos hmax) hden).2
  rw [pow_two kmin, pow_two kmax]
  exact le_trans (mul_le_mul_of_nonneg_left hm (mul_nonneg (le_of_lt hmin) (le_of_lt hmin)))
    (mul_le_mul_of_nonneg_right hnum (mul_nonneg (le_of_lt hmax) (le_of_lt hmax)))

theorem involution_even_odd (x y : ℝ) :
    ((x+y)/2)^2-((x-y)/2)^2=x*y := by ring

theorem decomposed_negative_bound (ep em z v rho : ℝ)
    (h : -(1-rho)*v ≤ z) :
    ep-em-(1-rho)*v ≤ ep-em+z := by linarith

theorem source_price (a p neg : ℝ) (ha : 0 < a) (h : neg ≤ a^6*p) :
    neg/a^6 ≤ p := by
  apply (div_le_iff₀ (pow_pos ha 6)).2
  nlinarith only [h]

#print axioms mixed_odds_reset
#print axioms minorization_ratio
#print axioms involution_even_odd
#print axioms decomposed_negative_bound
#print axioms source_price
