import TargetStressDecay.Scales

/-! Use a test of size x^10 and a transfer split at relative radius x^(-84). The source estimate only needs exponent 25. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
theorem high_gain_at {B G : ℝ → ℝ} {K E x : ℝ} (k : 0 ≤ K)
    (h : ∀ L : ℝ, 4 ≤ L → scaled G 6 (E/2) ≤ K * (L^4 * (scaled B 5 E)^2 + 1 / L^21)) (u : 2 ≤ x)
    (b : 0 ≤ scaled B 5 E) (s : scaled B 5 E ≤ 1 / x^125) :
    scaled G 6 (E/2) ≤ 2 * K / x^210 := by
  have z : 0 < x := by linarith
  have r : 4 ≤ x^10 :=
    le_trans (show (4:ℝ) ≤ 2^10 by norm_num) (pow_le_pow_left₀ (by norm_num) u _)
  calc
    _ ≤ K * ((x^10)^4 * (scaled B 5 E)^2 + 1 / (x^10)^21) := h _ r
    _ ≤ K * ((x^10)^4 * (1 / x^125)^2 + 1 / (x^10)^21) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b s _) (by positivity)) _) k
    _ = _ := by field_simp; ring

theorem gain_at {B G : ℝ → ℝ} {A K E e x : ℝ} (a : 0 ≤ A) (k : 0 ≤ K)
    (lo : Low B G A e) (hi : ∀ L : ℝ, 4 ≤ L → scaled G 6 (E/2) ≤ K * (L^4 * (scaled B 5 E)^2 + 1 / L^21))
    (p : 0 < E) (q : E ≤ e) (u : 2 ≤ x)
    (b : 0 ≤ scaled B 5 E) (s : scaled B 5 E ≤ 1 / x^125) :
    scaled B 5 (E/2) ≤ A * (1 + 2*K) / x^126 := by
  have z : 0 < x := by linarith
  have h := high_gain_at k hi u b s
  calc
    _ ≤ A * (1 / (x^42)^3 + (x^42)^2 * scaled G 6 (E/2)) :=
      lo _ (by positivity) (by linarith) _ (one_le_pow₀ (by linarith))
    _ ≤ A * (1 / (x^42)^3 + (x^42)^2 * (2 * K / x^210)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left h (by positivity)) _) a
    _ = _ := by field_simp

theorem gain {B G : ℝ → ℝ} {A K E e x : ℝ} (a : 0 ≤ A) (k : 0 ≤ K)
    (lo : Low B G A e) (hi : High B G K e 21)
    (p : 0 < E) (q : E ≤ e) (u : 2 ≤ x)
    (b : 0 ≤ scaled B 5 E) (s : scaled B 5 E ≤ 1 / x^125) :
    scaled B 5 (E/2) ≤ A * (1 + 2*K) / x^126 :=
  gain_at a k lo (hi E p q) p q u b s

theorem step_constant {x C R : ℝ} (p : 0 < x) (q : 0 < R) (u : C*R^125 ≤ x) :
    C / x^126 ≤ 1 / (x*R)^125 := by
  rw [mul_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show 126 = (125:ℕ)+1 from rfl,pow_succ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left u (by positivity)

end
end TargetStressDecay

#print axioms TargetStressDecay.high_gain_at
#print axioms TargetStressDecay.gain_at
#print axioms TargetStressDecay.gain
#print axioms TargetStressDecay.step_constant
