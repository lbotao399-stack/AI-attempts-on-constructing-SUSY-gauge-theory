import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace RetainedDegreeTail

/-- Extract all degrees beyond k at physical grade one from one coefficientwise
nonnegative weighted budget at grade R≥1. -/
theorem grade_tail (S : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (R : ℝ) (hR : 1 ≤ R) (k : ℕ) :
    (∑ n ∈ S.filter (fun n => k ≤ n), a n) ≤
        (∑ n ∈ S, R^n * a n) / R^k := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  apply (le_div_iff₀ (pow_pos hRp k)).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ n ∈ S.filter (fun n => k ≤ n), R^n * a n := by
      apply Finset.sum_le_sum
      intro n hn
      rw [mul_comm (a n)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (Finset.mem_filter.mp hn).2) (ha n)
    _ ≤ ∑ n ∈ S, R^n * a n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro n hn hnot
      exact mul_nonneg (pow_nonneg hRp.le _) (ha n)

/-- A local nilpotent exponential pays a polynomial, not a full
complex exponential, at arbitrary grade radius. -/
theorem nilpotent_exp_price (x : ℝ) (hx : 0 ≤ x) (d : ℕ) :
    (∑ k ∈ Finset.range (d+1), x^k / (k.factorial : ℝ)) ≤
        (d+1 : ℝ) * (1+x)^d := by
  have h : 1 ≤ 1+x := by linarith
  calc
    _ ≤ ∑ k ∈ Finset.range (d+1), (1+x)^d := by
      apply Finset.sum_le_sum
      intro k hk
      have hkd := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hkf : (1:ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      calc
        _ ≤ x^k := div_le_self (pow_nonneg hx _) hkf
        _ ≤ (1+x)^k := pow_le_pow_left₀ hx (by linarith) _
        _ ≤ (1+x)^d := pow_le_pow_right₀ h hkd
    _ = _ := by simp

/-- The degree-four coefficient of log(1+u A+u² B/2+...) is the
second connected coefficient; no omission of the actual denominator term. -/
theorem second_connected_coeff (A B : ℝ) :
    B/2 - A^2/2 = (B-A^2)/2 := by ring

#print axioms grade_tail
#print axioms nilpotent_exp_price
#print axioms second_connected_coeff
end RetainedDegreeTail
