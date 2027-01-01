import SeedBudget.Band

/-! Fixed powers of the radius multiply the true thresholds, with exponential tails charged against the same lower threshold. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Filter Topology
variable {g₀ g r t σ c M : ℝ} {β : ℂ}

variable (p : Comparison) {ε : ℝ}

theorem low (A : ℝ) (n : ℕ) (he : 0 < ε) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, A*(Real.log ((g₀^2)⁻¹))^n ≤
      ε*Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2) := by
  filter_upwards [slow (A/ε) n] with g₀ h
  rw [div_mul_eq_mul_div,div_le_iff₀ he,mul_comm _ ε] at h
  exact h

theorem high (A : ℝ) (n : ℕ) (he : 0 < ε) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, A*(Real.log ((g₀^2)⁻¹))^n*g₀*
      Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2) ≤ ε := by
  filter_upwards [small (A/ε) n 1] with g₀ h
  rw [pow_one,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ he,one_mul] at h
  exact h

theorem cubic (hM : 0 ≤ M) (n : ℕ) (he : 0 < ε) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*r^n*t ≤ ε := by
  filter_upwards [high (M*2^n*p.Ct) (2*n) he] with g₀ h
  intro g r t β b
  have hr := b.radius
  have ht := b.size
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr b.r_hi n) hM) b.t_hi
    ht.le (by positivity)).trans ?_
  rwa [mul_pow,← pow_mul,show M*(2^n*(Real.log ((g₀^2)⁻¹))^(2*n))*
      (p.Ct*g₀*Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2)) =
      M*2^n*p.Ct*(Real.log ((g₀^2)⁻¹))^(2*n)*g₀*
      Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2) by ring]

theorem tail (hM : 0 ≤ M) (n : ℕ) (he : 0 < ε) (hσ : 0 < σ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*r^n*Real.exp (-σ*r) ≤ ε*t := by
  filter_upwards [low (M*2^n) (2*n) (mul_pos he p.ct_pos),
    RatioWords.radii (show 0 < 50*σ by positivity) 1] with g₀ h hR
  intro g r t β b
  have hx := (hR r b.r_lo).2
  rw [show 50*σ/50 = σ by ring,inv_mul_le_iff₀ b.pos,mul_one] at hx
  have hr := b.radius
  have hb : M*r^n ≤ _ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr b.r_hi n) hM).trans
    (by rw [mul_pow,← pow_mul,← mul_assoc]; exact h :
      M*(2*(Real.log ((g₀^2)⁻¹))^2)^n ≤ ε*p.ct*Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2))
  refine (mul_le_mul hb hx (Real.exp_nonneg _) (by have := p.ct_pos; positivity)).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left b.t_lo he.le)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.low
#print axioms XuGap.SeedBudget.high
#print axioms XuGap.SeedBudget.cubic
#print axioms XuGap.SeedBudget.tail
