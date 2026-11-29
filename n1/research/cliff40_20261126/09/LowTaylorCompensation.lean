import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace LowTaylorCompensation
open Polynomial

/-- An exact moving-center Taylor cancellation for arbitrary scalar polynomial.
The physical multilinear analogue is proved in the companion analytic note. -/
theorem moving_center_poly (f : ℝ[X]) (u : ℝ) :
    derivative (f + derivative f * (C u - X) +
      C (1/2 : ℝ) * derivative (derivative f) * (C u - X)^2) =
    C (1/2 : ℝ) * derivative (derivative (derivative f)) * (C u - X)^2 := by
  simp only [derivative_add, derivative_mul, derivative_sub, derivative_C,
    derivative_X, derivative_pow, zero_sub, zero_mul, zero_add]
  have h2 : C (1/2:ℝ) * C ((2:ℕ):ℝ) = 1 := by
    rw [← map_mul]
    norm_num
  linear_combination -(derivative (derivative f) * (C u - X)) * h2


/-- Squared circulation over four edges cannot vanish if the linearized
curvature is nonzero. -/
theorem curl_four (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

/-- A Hermitian inverse-coercivity calculation after passing to real
quadratic-form values: the original lower bound and norm bound imply
the claimed lower bound on the inverse form. -/
theorem inverse_energy_lower (γ C normV normW energy : ℝ)
    (hγ : 0 ≤ γ) (hC : 0 < C)
    (hV : 0 ≤ normV) (hW : 0 ≤ normW)
    (hop : normV ≤ C*normW)
    (henergy : γ*normW^2 ≤ energy) :
    (γ/C^2)*normV^2 ≤ energy := by
  have hsq : normV^2 ≤ (C*normW)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hop) (add_nonneg hV (mul_nonneg hC.le hW))]
  have hC2 : 0 < C^2 := sq_pos_of_pos hC
  have hmul := mul_le_mul_of_nonneg_left hsq hγ
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hC2).2
  calc
    γ * normV^2 ≤ γ*(C*normW)^2 := hmul
    _ = (γ*normW^2)*C^2 := by ring
    _ ≤ energy*C^2 := mul_le_mul_of_nonneg_right henergy hC2.le

/-- Positive averages commute with a finite lower-bound sum. -/
theorem trace_average_lower (a b c γ : ℝ) (ha : γ ≤ a) (hb : γ ≤ b) (hc : γ ≤ c) :
    γ ≤ (a+b+c)/3 := by linarith

#print axioms moving_center_poly
#print axioms curl_four
#print axioms inverse_energy_lower
#print axioms trace_average_lower
end LowTaylorCompensation
