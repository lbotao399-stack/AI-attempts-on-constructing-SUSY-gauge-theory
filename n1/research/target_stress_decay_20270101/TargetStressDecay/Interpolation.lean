import TargetStressDecay.Dyadic

/-! Recover bounds on every positive energy from the downward iteration and polynomial growth. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
theorem interpolate {B : ℝ → ℝ} (mono : ∀ x y, 0 < x → x ≤ y → B x ≤ B y)
    {E : ℝ} (p : 0 < E) {M : ℕ} (d : ∀ n : ℕ,
      B (E / 2^n) ≤ (E / 2^n)^5 * (1 / (2:ℝ)^n)^M)
    {x : ℝ} (u : 0 < x) (v : x ≤ E) :
    B x ≤ (2^5 * (2/E)^M) * x^(5+M) := by
  obtain ⟨n,a,b⟩ := exists_nat_pow_near ((one_le_div u).mpr v) (by norm_num : (1:ℝ) < 2)
  have y : 0 < (2:ℝ)^n := by positivity
  have s : x ≤ E / 2^n := (le_div_iff₀ y).mpr ((mul_comm _ _).trans_le ((le_div_iff₀ u).mp a))
  have t : E / 2^n ≤ 2*x := by
    apply (div_le_iff₀ y).mpr
    have r := (div_lt_iff₀ u).mp b
    rw [pow_succ] at r
    exact r.le.trans_eq (by ring)
  have h : (1:ℝ) / 2^n ≤ 2/E*x := by
    apply le_of_mul_le_mul_left _ p
    calc
      _ = E / 2^n := by ring
      _ ≤ 2*x := t
      _ = _ := by field_simp
  calc
    _ ≤ _ := (mono _ _ u s).trans (d n)
    _ ≤ (2*x)^5 * (2/E*x)^M := mul_le_mul (pow_le_pow_left₀ (by positivity) t _)
      (pow_le_pow_left₀ (by positivity) h _) (by positivity) (by positivity)
    _ = _ := by rw [pow_add x,mul_pow,mul_pow]; ring

theorem global_bound {B : ℝ → ℝ} {E A K : ℝ} {M m : ℕ} (p : 0 < E) (a : 0 ≤ A)
    (h : ∀ x, 0 < x → x ≤ E → B x ≤ A * x^M)
    (k : ∀ x, 0 < x → B x ≤ K * (1+x)^m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, 0 < x → B x ≤ C * x^M * (1+x)^m := by
  refine ⟨max A (K/E^M),a.trans (le_max_left _ _),fun x u => ?_⟩
  rcases le_total x E with v|v
  · have d := one_le_pow₀ (show 1 ≤ 1+x by linarith) (n := m)
    exact ((h x u v).trans (mul_le_mul_of_nonneg_right (le_max_left _ (K/E^M))
      (pow_nonneg u.le M))).trans (le_mul_of_one_le_right
        (mul_nonneg (a.trans (le_max_left _ _)) (pow_nonneg u.le _)) d)
  have t := (div_le_iff₀ (pow_pos p M)).mp (le_max_right A (K/E^M))
  exact (k x u).trans (mul_le_mul_of_nonneg_right (t.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le v M) (a.trans (le_max_left _ _))))
      (by positivity))

end
end TargetStressDecay

#print axioms TargetStressDecay.interpolate
#print axioms TargetStressDecay.global_bound
