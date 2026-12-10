import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace D06SparseTerminal135

/-- The common held observation factor O drops from the derivative of a
conditional cell source quotient. The derivatives of unheld likelihoods
are zero as a function of this held coordinate in the application. -/
theorem heldObservationDerivative (O Op A Ap B Bp : ℝ)
    (hO : O ≠ 0) (hB : B ≠ 0) :
    ((Op*A+O*Ap)*(O*B)-(O*A)*(Op*B+O*Bp))/(O*B)^2 =
      (Ap*B-A*Bp)/B^2 := by
  field_simp
  ring

/-- Finite total-covariance decomposition with the actual conditional
first and mixed moments. The separator gives p_i=f_i*g_i for far pairs;
this identity also keeps the nontrivial exterior mean covariance. -/
theorem totalCovariance {ι : Type*} [Fintype ι]
    (w f g p : ι → ℝ) :
    (∑ i,w i*p i) - (∑ i,w i*f i)*(∑ i,w i*g i) =
      (∑ i,w i*(p i-f i*g i)) +
      ((∑ i,w i*(f i*g i)) - (∑ i,w i*f i)*(∑ i,w i*g i)) := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Boundary interpolation support: every local derivative term that
has identical held-S dependence cancels from the difference. The actual
read support determines these identities in the text. -/
theorem boundaryDerivativeZero {ι : Type*} [Fintype ι]
    (d d' : ι → ℝ) (h : ∀ i,d i=d' i) :
    (∑ i,d' i)-(∑ i,d i)=0 := by
  simp only [← h, sub_self]

/-- Absolute Hessian form bound persists under the cap interpolation.
The actual Neumann covariance uses the restricted covariant Hessian. -/
theorem interpolatedHessian (x y K l : ℝ)
    (hx : |x| ≤ K) (hy : |y| ≤ K) (hl : 0 ≤ l) (hr : l ≤ 1) :
    |(1-l)*x+l*y| ≤ K := by
  calc
    |(1-l)*x+l*y| ≤ |(1-l)*x|+|l*y| := abs_add_le _ _
    _ = (1-l)*|x|+l*|y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hr), abs_of_nonneg hl]
    _ ≤ (1-l)*K+l*K := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hr)) (mul_le_mul_of_nonneg_left hy hl)
    _ = K := by ring

#print axioms heldObservationDerivative
#print axioms totalCovariance
#print axioms boundaryDerivativeZero
#print axioms interpolatedHessian
end D06SparseTerminal135
