import TargetStressDecay.Growth

/-! One step in the heat cutoff. The larger endpoint supplies both field powers. Only the smaller endpoint is used for heat decay. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def decayConstant (k m : ℕ) := (2:ℝ)^(k+1) * 3^m * (Nat.factorial (k+m+1) : ℝ)

theorem decay_pos (k m : ℕ) : 0 < decayConstant k m := by
  unfold decayConstant
  positivity

theorem exp_factor {x : ℝ} (u : 0 < x) (n : ℕ) :
    Real.exp (-x) * x^n ≤ (Nat.factorial (n+1) : ℝ) / x := by
  rw [Real.exp_neg,inv_mul_eq_div]
  apply (div_le_div_iff₀ (Real.exp_pos _) u).mpr
  rw [← pow_succ,mul_comm (Nat.factorial (n+1) : ℝ)]
  exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ u.le _)

theorem decay_step {x r C : ℝ} (q : 1 ≤ x) (s : 1 ≤ r) (c : 0 ≤ C) (k m : ℕ) :
    2 * Real.exp (-x) * (C * (2*x/r)^k * (1 + 2*x/r)^m) ≤
      C * decayConstant k m / r^k / x := by
  have p : 0 < x := by linarith
  have t : 0 < r := by linarith
  have h : 1+2*x/r ≤ 3*x := by
    have z := div_le_self (by positivity : 0 ≤ 2*x) s
    linarith
  calc
    _ ≤ 2 * Real.exp (-x) * (C * (2*x/r)^k * (3*x)^m) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h _) (by positivity)) (by positivity)
    _ = C * 2^(k+1) * 3^m / r^k * (Real.exp (-x) * x^(k+m)) := by
      rw [div_pow, mul_pow, mul_pow, pow_succ, pow_add]; ring
    _ ≤ C * 2^(k+1) * 3^m / r^k * ((Nat.factorial (k+m+1) : ℝ) / x) :=
      mul_le_mul_of_nonneg_left (exp_factor p _) (by positivity)
    _ = _ := by unfold decayConstant; ring

theorem decay_start {r C : ℝ} (s : 1 ≤ r) (c : 0 ≤ C) (k m : ℕ) :
    C * (1/r)^k * (1 + 1/r)^m ≤ C * 2^m / r^k := by
  have p : 0 < r := by linarith
  have h : 1+1/r ≤ 2 := by linarith [div_le_self (by norm_num : (0:ℝ) ≤ 1) s]
  calc
    _ ≤ C * (1/r)^k * 2^m := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h _) (by positivity)
    _ = _ := by rw [div_pow,one_pow];ring

end
end TargetStressDecay

#print axioms TargetStressDecay.decayConstant
#print axioms TargetStressDecay.decay_pos
#print axioms TargetStressDecay.exp_factor
#print axioms TargetStressDecay.decay_step
#print axioms TargetStressDecay.decay_start
