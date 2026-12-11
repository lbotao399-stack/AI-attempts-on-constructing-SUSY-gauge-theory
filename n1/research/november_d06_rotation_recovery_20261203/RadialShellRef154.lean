import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Defs

namespace D06RadialShellRef154
open scoped BigOperators

def harmonic4 (x y z w : ℚ) : ℚ :=
  x^4+y^4+z^4+w^4-(x^2+y^2+z^2+w^2)^2/2

/-- Actual half-Hadamard action before eliminating the all-odd term by signs. -/
theorem hadamard_harmonic (x y z w : ℚ) :
    harmonic4 ((x+y+z+w)/2) ((x-y+z-w)/2) ((x+y-z-w)/2) ((x-y-z+w)/2) =
      -(harmonic4 x y z w)/2+6*x*y*z*w := by
  unfold harmonic4
  ring

/-- Complete radial shells annihilate the all-odd term after a single sign flip. -/
theorem odd_pair (x y z w : ℚ) :
    ((-(harmonic4 x y z w)/2+6*x*y*z*w)+
    (-(harmonic4 (-x) y z w)/2+6*(-x)*y*z*w))/2 = -(harmonic4 x y z w)/2 := by
  unfold harmonic4
  ring

/-- Exact square-phase difference used in the complete rational Gauss bound. -/
theorem phase_difference (a h m s : ℤ) :
    (a*(s+h)^2+m*(s+h))-(a*s^2+m*s)=(a*h^2+m*h)+(2*a*h)*s := by ring

/-- Physical dimension four: R^4 / q² times (R/q)^(-2) is R². -/
theorem dimension_balance (R q U : ℚ) (h : R=q*U) : R^4 = R^2*q^2*U^2 := by
  rw [h]
  ring

/-- Last finite Parseval-to-adversarial-shell step, squared form. -/
theorem shell_lone (S : Finset ℕ) (values : ℕ → ℚ) (R C : ℚ)
    (hs : (S.card : ℚ) ≤ R^2)
    (he : ∑ n ∈ S, (values n)^2 ≤ C^2*R^4) :
    (∑ n ∈ S, |values n|)^2 ≤ C^2*R^6 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℚ)) (fun n => |values n|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  calc
    _ ≤ (S.card:ℚ)*(∑ n ∈ S, (values n)^2) := h
    _ ≤ (S.card:ℚ)*(C^2*R^4) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ R^2*(C^2*R^4) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by ring

#print axioms hadamard_harmonic
#print axioms odd_pair
#print axioms phase_difference
#print axioms dimension_balance
#print axioms shell_lone
end D06RadialShellRef154
