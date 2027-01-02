import SeedAnnulus.Actual

/-! The original very large threshold is the exact real power 0.98 of the comparison coupling. Work with its fiftieth power and retain all band constants. -/
namespace XuGap.SeedReserves
noncomputable section
open scoped BigOperators

open SeedBudget Filter Topology
variable {g₀ g r t σ M ε : ℝ} {β : ℂ}

def large (g₀ : ℝ) := g₀^(49/50:ℝ)

theorem large_pos (h : 0 < g₀) : 0 < large g₀ := Real.rpow_pos_of_pos h _

theorem power (h : 0 < g₀) : (large g₀)^50 = g₀^49 := by
  rw [large,← Real.rpow_mul_natCast h.le,show 49 / 50 * ((50:ℕ):ℝ) = ((49:ℕ):ℝ) by norm_num,
    Real.rpow_natCast]

theorem polynomial (M : ℝ) (n q : ℕ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, (M*(Real.log ((g₀^2)⁻¹))^n*
      (Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2))^q)^50 * g₀ ≤ 1 := by
  filter_upwards [small (M^50) (n*50) (q*50)] with g₀ h
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,mul_right_comm]
  exact h

theorem upper (M : ℝ) (n : ℕ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, M*(Real.log ((g₀^2)⁻¹))^n*g₀*
      Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2) ≤ large g₀ := by
  filter_upwards [self_mem_nhdsWithin,polynomial M n 1] with g₀ h0 h
  change 0 < g₀ at h0
  rw [pow_one] at h
  apply le_of_pow_le_pow_left₀ (by decide : (50:ℕ) ≠ 0) (large_pos h0).le
  rw [power h0,mul_right_comm _ g₀,mul_pow,show g₀^50 = g₀*g₀^49 by ring,
    ← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) h

end
end XuGap.SeedReserves
#print axioms XuGap.SeedReserves.large
#print axioms XuGap.SeedReserves.large_pos
#print axioms XuGap.SeedReserves.power
#print axioms XuGap.SeedReserves.polynomial
#print axioms XuGap.SeedReserves.upper
