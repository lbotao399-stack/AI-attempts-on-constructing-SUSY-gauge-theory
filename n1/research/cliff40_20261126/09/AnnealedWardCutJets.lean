import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open scoped BigOperators

namespace AnnealedWardCutJets

-- Quotient derivatives (first and second, independent noncommuting marks
-- are represented as mixed partials in the prescribed composition parameters).
theorem quotient_first (z n f z1 n1 f1 : ℝ)
    (h : z*f=n) (h1 : z*f1+z1*f=n1) :
    z*f1=n1-z1*f := by linarith

theorem quotient_mixed (z f f1 f2 f12 z1 z2 z12 n12 : ℝ)
    (h : z*f12+z1*f2+z2*f1+z12*f=n12) :
    z*f12=n12-z1*f2-z2*f1-z12*f := by linarith

-- Ordered composition parameter mixed finite difference on a polynomial.
theorem bilinear_difference (a b c d h : ℝ) :
    (a+b*h+c*h+d*h*h)-(a+b*h)-(a+c*h)+a=d*h*h := by ring

-- Exponent choice: K >= M+r+3 and M' >= M+K*r+1.
theorem power_margin (M Kr Mp : ℝ) (h : M+Kr+1 ≤ Mp) :
    Kr-Mp ≤ -M-1 := by linarith

theorem step_margin (M K r : ℝ) (h : M+r+3 ≤ K) :
    r+2-K ≤ -M-1 := by linarith

-- Ratio bound after changing variables; only probability density comparison.
theorem ratio_payment (L z z' C : ℝ) (hL : 0 ≤ L)
    (h : z ≤ C*z') : z*L ≤ C*z'*L := by
  exact mul_le_mul_of_nonneg_right h hL

-- Interpolate two actual nonnegative bounds on the SAME weighted integral.
theorem geometric_payment (a u v : ℝ) (ha : 0 ≤ a)
    (hu : a ≤ u) (hv : a ≤ v) : a*a ≤ u*v := by
  exact mul_le_mul hu hv ha (ha.trans hu)

-- A max-distance exponential pays an independent shell for each of r marks.
theorem mark_max_sum (r : ℕ) (D : ℝ) (d : Fin r → ℝ)
    (h : ∀ i, d i ≤ D) : (∑ i, d i) ≤ (r : ℝ)*D := by
  calc
    (∑ i, d i) ≤ ∑ _i : Fin r, D := Finset.sum_le_sum (fun i _ => h i)
    _ = (r : ℝ)*D := by simp

-- Source endpoint and marked anchor distances spend separate pieces of
-- the raw connected-label and actual cumulant metric reserve.
theorem mark_metric (d D L S : ℝ) (h1 : d+D ≤ 2*L+S) :
    (d+D)/2 ≤ L+S/2 := by linarith

#print axioms geometric_payment
#print axioms mark_max_sum
#print axioms mark_metric
#print axioms quotient_first
#print axioms quotient_mixed
#print axioms bilinear_difference
#print axioms power_margin
#print axioms step_margin
#print axioms ratio_payment
end AnnealedWardCutJets
