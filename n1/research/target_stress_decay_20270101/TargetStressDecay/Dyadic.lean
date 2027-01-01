import TargetStressDecay.Gain

/-! Choose the transfer parameters first, then one starting energy for the desired power. The successive windows shrink all the way to zero. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
variable {B G : ℝ → ℝ} {e A K : ℝ}

theorem iteration (a : 0 ≤ A) (k : 0 ≤ K) (lo : Low B G A e) (hi : High B G K e 21)
    (nonneg : ∀ E, 0 < E → 0 ≤ B E) (seed : Seed B e) {R : ℝ} (q : 1 ≤ R) :
    ∃ E, 0 < E ∧ E ≤ e ∧ ∀ n : ℕ, scaled B 5 (E / 2^n) ≤ 1 / R^n := by
  let x := max 2 (A*(1+2*K)*R^125)
  have x₂ : 2 ≤ x := le_max_left _ _
  have x₀ : 0 < x := by linarith
  have x₁ : 1 ≤ x := by linarith
  have r : 0 < R := by linarith
  obtain ⟨E,p,g,h⟩ := seed (1 / x^125) (by positivity)
  have step (n : ℕ) : scaled B 5 (E / 2^n) ≤ 1 / (x * R^n)^125 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have u : 0 < E / 2^n := by positivity
      have v := (div_le_self p.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))).trans g
      have y : x ≤ x * R^n := le_mul_of_one_le_right x₀.le (one_le_pow₀ q)
      have b : 0 ≤ scaled B 5 (E / 2^n) := div_nonneg (nonneg _ u) (by positivity)
      rw [pow_succ (2:ℝ) n, pow_succ R n,← div_div,← mul_assoc x]
      exact (gain a k lo hi u v (x₂.trans y) b ih).trans
        (step_constant (x := x * R^n) (C := A * (1+2*K)) (x₀.trans_le y) r
          ((le_max_right _ _).trans y))
  refine ⟨E,p,g,fun n => (step n).trans (one_div_le_one_div_of_le (by positivity) ?_)⟩
  have u : R^n ≤ x * R^n := le_mul_of_one_le_left (by positivity) x₁
  exact u.trans (le_self_pow₀ ((one_le_pow₀ q).trans u) (by decide))

theorem dyadic (a : 0 ≤ A) (k : 0 ≤ K) (lo : Low B G A e) (hi : High B G K e 21)
    (nonneg : ∀ E, 0 < E → 0 ≤ B E) (seed : Seed B e) (M : ℕ) :
    ∃ E, 0 < E ∧ E ≤ e ∧ ∀ n : ℕ,
      B (E / 2^n) ≤ (E / 2^n)^5 * (1 / (2:ℝ)^n)^M := by
  obtain ⟨E,p,u,v⟩ := iteration a k lo hi nonneg seed (one_le_pow₀
    (by norm_num : (1:ℝ) ≤ 2) (n := M))
  refine ⟨E,p,u,fun n => ?_⟩
  have t := (div_le_iff₀ (show 0 < (E/2^n)^5 by positivity)).mp (v n)
  rw [div_pow (1:ℝ) _ M,one_pow,← pow_mul (2:ℝ) n M,Nat.mul_comm n M,pow_mul (2:ℝ) M n,mul_comm ((E/2^n)^5)]
  exact t

end
end TargetStressDecay

#print axioms TargetStressDecay.iteration
#print axioms TargetStressDecay.dyadic
