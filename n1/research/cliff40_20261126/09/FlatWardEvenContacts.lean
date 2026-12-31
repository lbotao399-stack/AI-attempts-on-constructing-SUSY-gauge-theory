import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators

namespace FlatWardEvenContacts

/-- Coefficients with even support remain even under finite convolution. -/
theorem odd_convolution_zero (a b : ℕ → ℝ) (n : ℕ)
    (hn : n % 2 = 1)
    (ha : ∀ k, k % 2 = 1 → a k = 0)
    (hb : ∀ k, k % 2 = 1 → b k = 0) :
    ∑ i ∈ Finset.range (n+1), a i * b (n-i) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hi' : i ≤ n := by
    have h := Finset.mem_range.mp hi
    omega
  by_cases h : i % 2 = 1
  · rw [ha _ h, zero_mul]
  · have h' : (n-i) % 2 = 1 := by omega
    rw [hb _ h', mul_zero]

/-- The normalized quotient recurrence preserves even parity at every
odd order when previous odd quotient coefficients vanish. -/
theorem odd_quotient_step (a b q : ℕ → ℝ) (n : ℕ)
    (hn : n % 2 = 1)
    (ha : a n = 0)
    (hb : ∀ k, k % 2 = 1 → b k = 0)
    (hq : ∀ k < n, k % 2 = 1 → q k = 0)
    (rec : q n = a n - ∑ i ∈ Finset.range n, b (n-i)*q i) :
    q n = 0 := by
  rw [rec,ha]
  have hs : ∑ i ∈ Finset.range n, b (n-i)*q i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : i % 2 = 1
    · rw [hq i hi' h,mul_zero]
    · have h' : (n-i) % 2 = 1 := by omega
      rw [hb _ h',zero_mul]
  rw [hs,sub_zero]

/-- Fixed K=2 flat remainder uses epsilon^4 N^4 R^14. -/
theorem order_two_payment (ε N R : ℝ) :
    R^2*(ε*N*R^3)^4 = ε^4*N^4*R^14 := by ring

/-- Fixed K=4 flat remainder uses epsilon^6 N^6 R^20. -/
theorem order_four_payment (ε N R : ℝ) :
    R^2*(ε*N*R^3)^6 = ε^6*N^6*R^20 := by ring

/-- Exponential total-word reserve pays an arbitrary long-tail threshold. -/
theorem long_word_tail (c k n : ℝ) (hc : 0 ≤ c) (hkn : n ≤ k) :
    Real.exp (-c*k) ≤ Real.exp (-c*n) := by
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc (sub_nonneg.mpr hkn)])

#print axioms odd_convolution_zero
#print axioms odd_quotient_step
#print axioms order_two_payment
#print axioms order_four_payment
#print axioms long_word_tail
end FlatWardEvenContacts
