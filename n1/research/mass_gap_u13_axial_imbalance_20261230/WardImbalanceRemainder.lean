import XuGap.WardImbalanceExcess

/-!
# An explicit error bound by the first omitted even factorial
-/

noncomputable section
open scoped BigOperators
namespace XuGap.WardImbalance

theorem two_later (x : ℝ) (n : ℕ) :
    term x (n+2) * ((n+2:ℕ):ℝ) * ((n+1:ℕ):ℝ) = x^2 * term x n := by
  rw [term,term,Nat.factorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,
    pow_add,pow_add,neg_sq]
  have hf : (n.factorial:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem next_bound (x : ℝ) (n : ℕ) :
    12 * term x (n+2+2) ≤ x^2 * term x (n+2) := by
  rw [← two_later]
  have ha : (4:ℝ) ≤ ((n+2+2:ℕ):ℝ) := by exact_mod_cast (show 4 ≤ n+2+2 by omega)
  have hb : (3:ℝ) ≤ ((n+2+1:ℕ):ℝ) := by exact_mod_cast (show 3 ≤ n+2+1 by omega)
  have hc : (12:ℝ) ≤ ((n+2+2:ℕ):ℝ) * ((n+2+1:ℕ):ℝ) :=
    (by norm_num : (12:ℝ) ≤ 4*3).trans (mul_le_mul ha hb (by norm_num) (by positivity))
  rw [mul_assoc,mul_comm 12]
  exact mul_le_mul_of_nonneg_left hc (term_nn _ _)

theorem cost_error (x : ℝ) :
    12 * (cost x - x^2) ≤ x^2 * cost x := by
  have he : (∑ i ∈ Finset.range 2, term x (i+2)) = x^2 := by
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,
      zero_add,leading]
    norm_num [term]
    left
    ring
  have h := (hasSum_nat_add_iff' (f := fun i => term x (i+2)) 2).mpr (cost_series x)
  rw [he] at h
  exact hasSum_le (next_bound x) (h.mul_left _) ((cost_series x).mul_left _)

theorem cost_control (x L : ℝ) (h : |x| ≤ L) :
    (12-L^2) * cost x ≤ 12*x^2 := by
  have hx : x^2 ≤ L^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hn := (sq_nonneg x).trans (cost_lower x)
  linarith only [cost_error x,mul_le_mul_of_nonneg_right hx hn]

#print axioms XuGap.WardImbalance.two_later
#print axioms XuGap.WardImbalance.next_bound
#print axioms XuGap.WardImbalance.cost_error
#print axioms XuGap.WardImbalance.cost_control

end XuGap.WardImbalance
