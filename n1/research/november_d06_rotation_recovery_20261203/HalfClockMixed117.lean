import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite scalar algebra for the hard half-clock mixed arc. -/
namespace D06R117HalfClockMixed

theorem denominator_identity (q z : ℝ) :
    q*z-((1-q)^2+q*z)= -(1-q)^2 := by ring

theorem local_cancellation (q z s : ℝ) (hz : z≠0)
    (hd : (1-q)^2+q*z ≠ 0) :
    4*q*s/((1-q)^2+q*z) - 4*s/z =
    -(4*s*(1-q)^2)/(z*((1-q)^2+q*z)) := by
  field_simp
  ring

theorem paired_real_weight (q r c : ℝ) (hr : r^2=q) :
    (4*q*(1-q)*c)*((1+q)) = 4*r^2*(1-q)*c*(1+q) := by rw [hr]

theorem relative_imag_weight (q r s : ℝ) (hr : r^2=q) :
    (4*q*s)*(1+q)=2*r*(1+q)*s*(2*r) := by
  rw [← hr]
  ring

theorem hard_den_small_q (q z : ℝ) (hq0 : 0≤q) (hq : q≤1/2) (hz : 0≤z) :
    (1/4:ℝ) ≤ (1-q)^2+q*z := by
  nlinarith [mul_nonneg hq0 hz, mul_nonneg (by linarith : 0≤1/2-q) (by linarith : 0≤3/2-q)]

theorem hard_den_large_q (q z c : ℝ) (hq : 1/2≤q) (hc : 0≤c) (hz : c≤z) :
    c/2≤(1-q)^2+q*z := by
  nlinarith [sq_nonneg (1-q), mul_nonneg (by linarith : 0≤q) (sub_nonneg.mpr hz), mul_nonneg hc (by linarith : 0≤q-1/2)]

#print axioms denominator_identity
#print axioms local_cancellation
#print axioms paired_real_weight
#print axioms relative_imag_weight
#print axioms hard_den_small_q
#print axioms hard_den_large_q
end D06R117HalfClockMixed
