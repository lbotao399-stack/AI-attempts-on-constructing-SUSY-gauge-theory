import SeedReserves.Threshold

/-! Fixed localization powers may multiply the very large threshold. Even its square divided by the physical chart scale becomes as small as prescribed. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {g₀ g r t σ M ε : ℝ} {β : ℂ}

theorem two_sides (M : ℝ) (n : ℕ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, M*(Real.log ((g₀^2)⁻¹))^n*large g₀ ≤ 1 ∧
      M*(Real.log ((g₀^2)⁻¹))^n*(large g₀)^2 ≤ g₀ := by
  filter_upwards [self_mem_nhdsWithin,polynomial M n 0,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with g₀ h0 h h1
  change 0 < g₀ at h0
  rw [pow_zero,mul_one] at h
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) zero_le_one
    rw [mul_pow,power h0,one_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one h0.le h1.le
      (by decide : (49:ℕ) ≠ 0)) (by positivity)).trans h
  apply le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) h0.le
  rw [mul_pow,pow_right_comm,power h0,show (g₀^49)^2 = g₀*g₀^47*g₀^50 by ring,
    ← mul_assoc,← mul_assoc]
  refine mul_le_of_le_one_left (by positivity) ?_
  exact mul_le_one₀ h (by positivity) (pow_le_one₀ h0.le h1.le)

theorem ratio (p : Comparison) (hM : 0 ≤ M) (n : ℕ) (he : 0 < ε) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*r^n*t ≤ ε*large g₀ := by
  filter_upwards [upper (M*2^n*p.Ct/ε) (2*n)] with g₀ h
  intro g r t β b
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ he,mul_comm _ ε] at h
  have hr := b.radius
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr b.r_hi n) hM) b.t_hi
    b.size.le (by positivity)).trans ?_
  rw [mul_pow,← pow_mul]
  exact (le_of_eq (by ring)).trans h

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.two_sides
#print axioms XuGap.SeedReserves.ratio
