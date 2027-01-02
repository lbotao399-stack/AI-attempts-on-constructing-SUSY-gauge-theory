import TargetThinAnnihilator.Integrated

/-! Sum over distinct pairs. The dependence on the number of marked coordinates and on the price of a pair is explicit. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem major_term {A b H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hh : 0 ≤ H)
    (m k : ℕ) {v : ℝ} (hv : v ≤ A * H^k) :
    coefficient b k * ((m.descFactorial (2*k) : ℝ) * v) ≤
      A * (((m:ℝ)^2 * b * H / 2)^k / k.factorial) := by
  calc
    _ ≤ coefficient b k * ((m.descFactorial (2*k) : ℝ) * (A * H^k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity))
        (coefficient_nn hb _)
    _ ≤ coefficient b k * (((m:ℝ)^(2*k)) * (A * H^k)) := by
      apply mul_le_mul_of_nonneg_left _ (coefficient_nn hb _)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow m (2*k))
        (by positivity)
    _ = _ := by
      unfold coefficient
      rw [pow_mul]
      simp only [mul_pow, div_eq_mul_inv]
      ring

theorem exp_tail (u : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∑ k ∈ Finset.range u, z^(k+1) / (k+1).factorial ≤ Real.exp z - 1 := by
  have h := Real.sum_le_exp_of_nonneg hz (u+1)
  rw [Finset.sum_range_succ'] at h
  rw [le_sub_iff_add_le]
  simpa using h

theorem exponential_bound {A b H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hh : 0 ≤ H)
    {m : ℕ} {B : ℕ → ℝ} (hv : ∀ k, 1 ≤ k → 2*k ≤ m → B k ≤ A * H^k) :
    allowance m b B ≤ A * (Real.exp ((m:ℝ)^2 * b * H / 2) - 1) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_tail (m/2) (by positivity)) ha)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_range] at hk
  exact major_term ha hb hh _ _ (hv _ (by omega) (by omega))

theorem linear_bound {A b H : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ b) (hh : 0 ≤ H)
    {m : ℕ} {B : ℕ → ℝ} (hv : ∀ k, 1 ≤ k → 2*k ≤ m → B k ≤ A * H^k)
    (ht : (m:ℝ)^2 * b * H ≤ 2) :
    allowance m b B ≤ A * ((m:ℝ)^2 * b * H) := by
  refine (exponential_bound ha hb hh hv).trans (mul_le_mul_of_nonneg_left ?_ ha)
  have hnn : 0 ≤ (m:ℝ)^2 * b * H / 2 := by positivity
  have h := Real.abs_exp_sub_one_le (show |(m:ℝ)^2 * b * H / 2| ≤ 1 by
    rw [abs_of_nonneg hnn]; linarith)
  rw [abs_of_nonneg hnn] at h
  exact (le_abs_self _).trans (h.trans (by linarith))

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.major_term
#print axioms TargetThinAnnihilator.exp_tail
#print axioms TargetThinAnnihilator.exponential_bound
#print axioms TargetThinAnnihilator.linear_bound
