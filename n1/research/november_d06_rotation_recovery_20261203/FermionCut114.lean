import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! R114 finite algebra for actual Wilson fermionic cut and shifted pair source.
No assertion about the analytical thermal measure is axiomatized. -/
namespace D06R114Fermion

theorem hard_cross_subtraction (q z d s : ℝ)
    (hd : d = (1-q)^2+q*z) (hz : z ≠ 0) (hd0 : d ≠ 0) :
    2*q*s/d - 2*s/z = -2*s*(1-q)^2/(z*d) := by
  field_simp
  rw [hd]
  ring

theorem imaginary_commutator_weight (k qN : ℝ) :
    (k - k*qN) - (-k + k*qN) = 2*(1-qN)*k := by ring

theorem squared_gap_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (1-q)^2 ≤ 1-q := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

theorem hard_cross_residual_bound (q a b d z s d0 c0 : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hab : a ≤ 2*b)
    (hd0 : 0 < d0) (hdd : d0 ≤ d)
    (hc0 : 0 < c0) (hzz : c0 ≤ z) (hs : |s| ≤ 1) :
    a*|(-2*s*(1-q)^2)/(z*d)| ≤ (4/(c0*d0))*(1-q)*b := by
  have hdpos : 0 < d := lt_of_lt_of_le hd0 hdd
  have hzpos : 0 < z := lt_of_lt_of_le hc0 hzz
  have hq : 0 ≤ 1-q := sub_nonneg.mpr hq1
  have hsq : (1-q)^2 ≤ 1-q := squared_gap_le q hq0 hq1
  have habs : |(-2*s*(1-q)^2)| ≤ 2*(1-q) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),
      abs_of_nonneg (sq_nonneg (1-q))]
    have hh : |s| *(1-q)^2 ≤ 1*(1-q)^2 :=
      mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    linarith
  have hden : c0*d0 ≤ z*d := mul_le_mul hzz hdd (le_of_lt hd0) (le_of_lt hzpos)
  calc
    a*|(-2*s*(1-q)^2)/(z*d)| =
      (a*|(-2*s*(1-q)^2)|)/(z*d) := by
        rw [abs_div, abs_of_pos (mul_pos hzpos hdpos)]
        ring
    _ ≤ ((2*b)*(2*(1-q)))/(z*d) := by
      apply div_le_div_of_nonneg_right _ (le_of_lt (mul_pos hzpos hdpos))
      exact mul_le_mul hab habs (abs_nonneg _) (by positivity)
    _ ≤ ((2*b)*(2*(1-q)))/(c0*d0) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos hc0 hd0) hden
    _ = (4/(c0*d0))*(1-q)*b := by ring

theorem hermitian_shift_expansion {R : Type*} [Ring R] (A B X P Q : R) :
    P*(A*X+X*B)*Q*(A*X+X*B) =
      P*A*X*Q*A*X + P*A*X*Q*X*B +
      P*X*B*Q*A*X + P*X*B*Q*X*B := by noncomm_ring

theorem same_slice_ordered_pair {R : Type*} [Ring R] (A B X : R) :
    A*A*X + X*B*B + A*X*B + A*X*B =
      A^2*X + X*B^2 + 2*(A*X*B) := by noncomm_ring

theorem ordered_endpoint_correction {R : Type*} [Ring R] (A B : R) :
    A*B + (B*A-A*B) = B*A := by noncomm_ring

theorem local_commutator_pair_cost (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

#print axioms hard_cross_subtraction
#print axioms imaginary_commutator_weight
#print axioms squared_gap_le
#print axioms hard_cross_residual_bound
#print axioms hermitian_shift_expansion
#print axioms same_slice_ordered_pair
#print axioms ordered_endpoint_correction
#print axioms local_commutator_pair_cost
end D06R114Fermion
