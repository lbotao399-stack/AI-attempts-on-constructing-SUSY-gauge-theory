import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace D06CenterForce139

theorem center_even_mark (h : ℝ → ℝ) (c v : ℝ)
    (ho : h (-c) = - h c) :
    h (-c) * (-v) = h c * v := by rw [ho]; ring

/-- The two mixed orientations are retained separately. -/
theorem two_leg_difference {R : Type*} [CommRing R] (d e r s : R) :
    d*e - (d-r)*(e-s) = d*s + r*(e-s) := by ring

theorem rare_center_form (r b v : ℝ) (h : r^2 ≤ b) :
    (r*v)^2 ≤ b*v^2 := by
  calc
    _ = r^2*v^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg v)

theorem oriented_clock (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0)
    (m s : ℕ) :
    x^(m+2*s)/(x*y)^s = x^m*(x/y)^s := by
  rw [two_mul,pow_add,pow_add,mul_pow,div_pow]
  field_simp [hx,hy]

theorem strict_pair_price (h W : ℝ) (hh : 0 < h) (hW : 0 < W) :
    h*W^2/(W^2+h^2) ≤ W/2 := by
  apply (div_le_iff₀ (by positivity : 0 < W^2+h^2)).2
  nlinarith only [mul_nonneg hW.le (sq_nonneg (W-h))]

theorem exponent_margin : (4:ℚ)* (109845/64000) > 2 + 1696/1000000 := by norm_num

/-- Frobenius cross product of two quaternion antisymmetric adjoint
rotations, in the common orientation. -/
theorem adjoint_cross_price (a b c d x y z u v w : ℝ) :
    a*b*(2*((4*c*x)*(4*d*u)+(4*c*y)*(4*d*v)+(4*c*z)*(4*d*w)))/32 =
    (a*c)*(b*d)*(x*u+y*v+z*w) := by ring

#print axioms adjoint_cross_price
#print axioms center_even_mark
#print axioms two_leg_difference
#print axioms rare_center_form
#print axioms oriented_clock
#print axioms strict_pair_price
#print axioms exponent_margin
end D06CenterForce139
