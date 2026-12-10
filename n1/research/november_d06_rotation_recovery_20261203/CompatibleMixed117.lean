import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Exact finite algebra supporting the literal compatible-source cross supplier. -/
namespace D06R117CompatibleMixed

theorem covariance_direct (z xy l x y : ℝ) (hz : z ≠ 0) :
    ((xy+l)*z-x*y)/z^2 =
      (xy/z-(x/z)*(y/z))+l/z := by
  field_simp
  ring

theorem gauge_no_loop (z xy x y : ℝ) (hz : z ≠ 0) :
    (xy*z-x*y)/z^2 = xy/z-(x/z)*(y/z) := by
  field_simp

theorem literal_loop_bound (q r L : ℝ) (h : q=r+L)
    (_hr : 0≤r) :
    r≤|q|+|L| := by
  rw [← add_sub_cancel_right r L] at h
  have hx : q-L≤|q|+|L| := by linarith [le_abs_self q,neg_le_abs L]
  linarith

theorem restricted_weight (s n M : ℝ) (_hs : 0≤s) (_hn : 0≤n)
    (h : s≤n) (hM : 0≤M) : M*s≤M*n := by
  exact mul_le_mul_of_nonneg_left h hM

theorem integrated_two_bin (a b x y : ℝ) :
    (a*x+b*y)^2≤(a^2+b^2)*(x^2+y^2) := by
  nlinarith [sq_nonneg (a*y-b*x)]

#print axioms covariance_direct
#print axioms gauge_no_loop
#print axioms literal_loop_bound
#print axioms restricted_weight
#print axioms integrated_two_bin
end D06R117CompatibleMixed
