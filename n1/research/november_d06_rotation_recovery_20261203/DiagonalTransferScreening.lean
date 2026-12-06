import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Exp
set_option autoImplicit false

theorem diagonal_denominator (A c s x b : ℝ) (h : c^2+s^2=1) :
  (A-2*c*x)^2+2*c^2*(1-x^2)+2*s^2*x^2+b =
    2*x^2-4*A*c*x+A^2+2*c^2+b := by
  linear_combination 2*x^2*h

theorem complex_pole_real_imag (x y : ℝ) (hr : 2*x^2-2*y^2-4*x+9/2=0)
    (hi : 4*x*y-4*y=0) (hy : y ≠ 0) :
    x=1 ∧ y^2=5/4 := by
  have h : (4*x-4)*y=0 := by linear_combination hi
  rcases mul_eq_zero.mp h with hz | hz
  · have hx : x=1 := by linarith
    constructor
    · exact hx
    · rw [hx] at hr; linarith
  · exact (hy hz).elim

theorem diagonal_phase_exclusion (r t : ℝ) (h : r*t=1) :
    ((r+t)/2)^2-((r-t)/2)^2=1 := by
  linear_combination h

theorem pole_trace (K : Type) [CommRing K] (W c s y x : K)
  (h : W^2+2*c^2*y^2+2*s^2*x^2=0) :
  4*(W^2+2*c^2*y^2-2*s^2*x^2) = -16*s^2*x^2 := by
  linear_combination 4*h

theorem centered_covariance (q r Q R e : ℝ) :
    (q*Q+e)-r*Q-R*q+r*R=(q-r)*(Q-R)+e := by ring

theorem gauge_averaging_error (B x z e : ℝ) (h : |x-B| ≤ e) (hz : |z-B| ≤ e)
 (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
 |w*x+(1-w)*z-B|≤e := by
  rw [show w*x+(1-w)*z-B = w*(x-B)+(1-w)*(z-B) by ring]
  calc
    _ ≤ |w*(x-B)|+|(1-w)*(z-B)| := abs_add_le _ _
    _ = w*|x-B|+(1-w)*|z-B| := by rw [abs_mul,abs_mul,abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hw')]
    _ ≤ w*e+(1-w)*e := add_le_add (mul_le_mul_of_nonneg_left h hw) (mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hw'))
    _ = e := by ring

#print axioms diagonal_denominator
#print axioms complex_pole_real_imag
#print axioms diagonal_phase_exclusion
#print axioms pole_trace
#print axioms centered_covariance
#print axioms gauge_averaging_error
