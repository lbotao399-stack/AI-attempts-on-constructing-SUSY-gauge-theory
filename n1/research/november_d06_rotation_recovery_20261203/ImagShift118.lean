import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exact algebra of noncommuting finite coefficient differences and scalar
    ratio/telescope prices. Analytic matrix spectral and nuclear facts are
    stated and proved in imag_shift118.md, not axiomatized as theorems. -/
namespace D06R118ImagShift
open scoped BigOperators

theorem telescope_step {R : Type*} [Ring R] (S₀ S₁ : R) (n : ℕ) :
    S₁^(n+1)-S₀^(n+1) =
      S₁^n*(S₁-S₀)+(S₁^n-S₀^n)*S₀ := by
  rw [pow_succ, pow_succ]
  noncomm_ring

theorem pair_difference {R : Type*} [Ring R] (A L M : R) :
    A-L*A*M = (1-L)*A*M + A*(1-M) := by noncomm_ring

theorem full_difference {R : Type*} [Ring R] (A A' L M : R) :
    A'-L*A*M = (A'-A)+(1-L)*A*M + A*(1-M) := by noncomm_ring

theorem inverse_diff {R : Type*} [Ring R] (M N : R) (hn : N*M=1) :
    N-1 = -N*(M-1) := by
  calc
    _ = - (N*M-N) := by rw [hn]; abel
    _ = _ := by noncomm_ring

theorem plaquette_square (a b c d : ℝ) :
    (a+b+c+d)^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (a-d),
    sq_nonneg (b-c), sq_nonneg (b-d), sq_nonneg (c-d)]

theorem first_imaginary_zero (x : ℝ) : (Complex.I * (x : ℂ)).re = 0 := by simp

theorem exp_trace_price {ι : Type*} (s : Finset ι) (x : ι→ℝ) (hx : ∀ i∈s, 0≤x i) :
    ∏ i ∈ s, (1+x i) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => by linarith [hx i hi]) (fun i hi => by simpa [add_comm] using Real.add_one_le_exp (x i))

theorem rank_price (p q : ℕ) : p+q ≤ 2*max p q := by
  omega

#print axioms telescope_step
#print axioms pair_difference
#print axioms full_difference
#print axioms inverse_diff
#print axioms plaquette_square
#print axioms first_imaginary_zero
#print axioms exp_trace_price
#print axioms rank_price
end D06R118ImagShift

