import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace D06R127SquareReview
open scoped BigOperators

-- Reflecting boundary of the half-line difference heat equation; at zero the diagonal is -3 rather than -2.
theorem heat_zero (p0 p1 p2 : ℝ) :
    (p1-2*p0+p1)-(p0-2*p1+p2)=(-3)*(p0-p1)+(p1-p2) := by ring

theorem heat_interior (p0 p1 p2 p3 : ℝ) :
    (p0-2*p1+p2)-(p1-2*p2+p3)=(p0-p1)-2*(p1-p2)+(p2-p3) := by ring

-- Centered periodized heat kernel dominates translations by autoconvolution/Cauchy.
theorem periodized_autocorr {ι : Type*} [Fintype ι] (s : ι ≃ ι) (v : ι → ℝ) :
    (∑ i, v i * v (s i)) ≤ ∑ i, v i ^ 2 := by
  have h : (∑ i, (2:ℝ)*(v i*v (s i))) ≤ ∑ i, (v i^2+v (s i)^2) := by
    exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i-v (s i))]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, s.sum_comp (fun i => (v i)^2)] at h
  linarith

-- Conditional on the Poisson clock the coordinate heat kernels factor.
theorem union_domination (x y z s : ℝ) (hx : x ≤ s) (hy : y ≤ s) (hz : z ≤ s)
    (hs : s ≤ 1) : 1-(1-x)*(1-y)*(1-z) ≤ 1-(1-s)^3 := by
  have a : (1-s)*(1-s) ≤ (1-x)*(1-y) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have b : (1-s)*(1-s)*(1-s) ≤ (1-x)*(1-y)*(1-z) :=
    mul_le_mul a (by linarith) (by linarith) (mul_nonneg (by linarith) (by linarith))
  linarith only [b, show (1-s)^3=(1-s)*(1-s)*(1-s) by ring]

-- Mixed near/far rows and unsplit tails. The contribution of a whole feature union at a step cannot exceed all walks.
theorem split_tail (own far raw budget tail : ℝ) (h : raw ≤ own+far) (ht : tail ≤ budget) :
    raw+tail ≤ own+far+budget := by linarith

#print axioms heat_zero
#print axioms heat_interior
#print axioms periodized_autocorr
#print axioms union_domination
#print axioms split_tail
end D06R127SquareReview
