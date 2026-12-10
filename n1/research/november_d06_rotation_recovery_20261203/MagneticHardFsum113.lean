import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite f-sum algebra and positive-upper local commutator decomposition.
No unbounded electric operator or analytical SYM measure is axiomatized. -/
namespace D06R113Fsum

theorem relative_commutator {R : Type*} [Ring R] (B C : R) :
    (B+C)^2 + (B-C)^2 - 2*(B+C)*(B-C) =
      4*C^2 + 2*(B*C-C*B) := by noncomm_ring

theorem hard_denominator (q z c : ℝ) (hq0 : 0 ≤ q) (hz : c ≤ z)
    (hc : 0 ≤ c) :
    min (1/4 : ℝ) (c/2) ≤ (1-q)^2 + q*z := by
  by_cases hq : q ≤ 1/2
  · have hsq : (1/4 : ℝ) ≤ (1-q)^2 := by
      nlinarith [sq_nonneg (q-1/2)]
    have hnon : 0 ≤ q*z := mul_nonneg hq0 (le_trans hc hz)
    linarith [min_le_left (1/4 : ℝ) (c/2)]
  · have hp : (c/2) ≤ q*z := by
      calc
        c/2 = (1/2)*c := by ring
        _ ≤ q*c := mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hq)) hc
        _ ≤ q*z := mul_le_mul_of_nonneg_left hz hq0
    linarith [min_le_right (1/4 : ℝ) (c/2), sq_nonneg (1-q)]

theorem geometric_two (q : ℝ) (n : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    1-q^(n+2) ≤ 2*(1-q^(n+1)) := by
  have hn : q^n ≤ 1 := pow_le_one₀ hq0 hq1
  have hpow : q^(n+1) ≤ q := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right hn hq0
  have h1 : 0 ≤ 1-q := by linarith
  have h2 : q^(n+1)*(1-q) ≤ 1-q := by
    simpa using mul_le_mul_of_nonneg_right (le_trans hpow hq1) h1
  rw [show n+2=(n+1)+1 by rfl, pow_succ]
  nlinarith

theorem paired_hard_bound (q a b denom d0 : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (hab : a ≤ 2*b) (hd0 : 0 < d0) (hd : d0 ≤ denom) :
    a*(1-q^2)/denom ≤ (4/d0)* (1-q)*b := by
  have hq2 : 0 ≤ 1-q^2 := by nlinarith
  have hq2' : 1-q^2 ≤ 2*(1-q) := by nlinarith [sq_nonneg (q-1)]
  have hp : 0 ≤ a*(1-q^2) := mul_nonneg ha0 hq2
  have hdpos : 0 < denom := lt_of_lt_of_le hd0 hd
  calc
    a*(1-q^2)/denom ≤ a*(1-q^2)/d0 :=
      div_le_div_of_nonneg_left hp hd0 hd
    _ ≤ ((2*b)*(2*(1-q)))/d0 := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hd0)
      exact mul_le_mul hab hq2' hq2 (by linarith)
    _ = (4/d0)*(1-q)*b := by ring

theorem bessel_ratio_bound (a b c ell : ℝ) (hrec : a-c=ell*b) (hc : c≤b) :
    a≤(1+ell)*b := by linarith

theorem overlap_pair (x y : ℝ) : 2*|x*y| ≤ x^2+y^2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]

theorem hard_volume_payment (W B : ℝ) : W^2*(W^3*B)=W^5*B := by ring

#print axioms relative_commutator
#print axioms hard_denominator
#print axioms geometric_two
#print axioms paired_hard_bound
#print axioms bessel_ratio_bound
#print axioms overlap_pair
#print axioms hard_volume_payment
end D06R113Fsum
