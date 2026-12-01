import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CentralRoughNextPinGap

/-- Five-term Cauchy bound for the straight-path, two root errors and
two averaging errors in the physical coarse gradient estimate. -/
theorem five_term_bound (a b c d e x : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hx : 0 ≤ x) (h : x ≤ a+b+c+d+e) :
    x^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2) := by
  have hs : 0 ≤ a+b+c+d+e := by positivity
  have hsq : x^2 ≤ (a+b+c+d+e)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hx hs)]
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (a-e),sq_nonneg (b-c),sq_nonneg (b-d),sq_nonneg (b-e),
    sq_nonneg (c-d),sq_nonneg (c-e),sq_nonneg (d-e)]

/-- Haar conjugation average of an SO(3) rotation has scalar value r.
Its lowest possible scalar is -1/3, which yields the sharp factor 1/3. -/
theorem orbit_gradient (r minus plus : ℝ)
    (hr0 : -(1/3:ℝ) ≤ r) (hr1 : r ≤ 1) (hm : 0 ≤ minus) (hp : 0 ≤ plus) :
    minus/3 ≤ ((1+r)/2)*minus + ((1-r)/2)*plus := by
  have h1 : (1/3:ℝ) ≤ (1+r)/2 := by linarith
  have h2 : 0 ≤ (1-r)/2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hm,mul_nonneg h2 hp]

/-- Exact parallelogram expansion with a real cross inner product. -/
theorem orbit_gradient_identity (a b cross r : ℝ) :
    a+b-2*r*cross =
      ((1+r)/2)*(a+b-2*cross)+((1-r)/2)*(a+b+2*cross) := by ring

/-- The diagonal Schur norm and fine gradient price are combined using
a single constant C satisfying both nonnegative coefficients. -/
theorem energy_price (A E L ell C : ℝ)
    (hA : 0 ≤ A) (hE : 0 ≤ E)
    (h1 : 40 ≤ C*L) (h2 : 10*L^4*(8*ell+L) ≤ C*L) :
    5*(8*A+8*L^4*ell*E+L^5*E) ≤ C*L*(A+E/2) := by
  nlinarith [mul_le_mul_of_nonneg_right h1 hA,
    mul_le_mul_of_nonneg_right h2 hE]

/-- A positive gradient multiplier plus the actual next normalized pin
implies the stated gap from the next covariant Poincare estimate. -/
theorem next_pin_gap (g d C grad pin norm2 : ℝ)
    (hg : 0 ≤ g) (hgrad : 0 ≤ grad) (hpin : 0 ≤ pin)
    (h1 : g ≤ 1) (h2 : g*C ≤ d) (hP : norm2 ≤ pin+C*grad) :
    g*norm2 ≤ pin+d*grad := by
  calc
    g*norm2 ≤ g*(pin+C*grad) := mul_le_mul_of_nonneg_left hP hg
    _ = g*pin+(g*C)*grad := by ring
    _ ≤ pin+d*grad := add_le_add (by simpa using mul_le_mul_of_nonneg_right h1 hpin)
       (mul_le_mul_of_nonneg_right h2 hgrad)

/-- The same-law signed mass error consumes at most half the gap. -/
theorem signed_gap_reserve (g err d : ℝ) (h : g-err ≤ d) (he : err ≤ g/2) :
    g/2 ≤ d := by linarith

/-- The CT perturbation reserve leaves a positive numerical-range floor. -/
theorem ct_half_gap (g delta before after : ℝ)
    (hbefore : g ≤ before) (hafter : before-delta ≤ after)
    (hdelta : delta ≤ g/2) : g/2 ≤ after := by linarith

#print axioms five_term_bound
#print axioms orbit_gradient
#print axioms orbit_gradient_identity
#print axioms energy_price
#print axioms next_pin_gap
#print axioms signed_gap_reserve
#print axioms ct_half_gap
end CentralRoughNextPinGap
