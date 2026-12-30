import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
noncomputable section
open scoped BigOperators
namespace ActualBoxCenter432
/-- A shift by an integral multiple of 2π in the actual centered
alias leaves every Fourier coefficient of the literal integer box
unchanged, before the square and product. -/
theorem exp_period_shift (q : ℝ) (m j : ℤ) :
    Complex.exp (Complex.I*((q+2*Real.pi*(m:ℝ))*(j:ℝ):ℝ)) =
       Complex.exp (Complex.I*(q*(j:ℝ):ℝ)) := by
  have he :
      Complex.I*((q+2*Real.pi*(m:ℝ))*(j:ℝ):ℝ) =
        Complex.I*(q*(j:ℝ):ℝ)+(↑(m*j):ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

/-- Centered site box and uncentered box differ by a single actual
phase, even at the removable sine-denominator values. -/
theorem box_site_translation {J : Type*} [Fintype J]
    (q : ℝ) (a : ℤ) (j : J→ℤ) :
    (∑ r,Complex.exp (Complex.I*(q*((j r:ℤ)-a:ℤ):ℝ))) =
      Complex.exp (Complex.I*(-q*(a:ℝ):ℝ)) *
        (∑ r,Complex.exp (Complex.I*(q*(j r:ℝ):ℝ))) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end ActualBoxCenter432
#print axioms ActualBoxCenter432.exp_period_shift
#print axioms ActualBoxCenter432.box_site_translation

