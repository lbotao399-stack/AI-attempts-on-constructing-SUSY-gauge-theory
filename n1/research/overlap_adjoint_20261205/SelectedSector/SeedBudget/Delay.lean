import SeedBudget.Queries

/-! The two inequivalent growth regimes in Section 7.2 use the comparison coupling throughout. All constants and orders are fixed before the delay. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Filter Topology

theorem logs :
    Tendsto (fun g₀ : ℝ => Real.log ((g₀^2)⁻¹)) (𝓝[>] 0) atTop := by
  simpa [Function.comp_def,inv_pow] using Real.tendsto_log_atTop.comp
    ((tendsto_pow_atTop (n := 2) (by decide)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))

theorem slow (M : ℝ) (n : ℕ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, M*(Real.log ((g₀^2)⁻¹))^n ≤
      Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2) := by
  filter_upwards [logs.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp logs).eventually (eventually_ge_atTop (max ((n:ℝ)+1) M))]
    with g₀ hx hy
  let x := Real.log ((g₀^2)⁻¹)
  change 1 ≤ x at hx
  change max ((n:ℝ)+1) M ≤ Real.log x at hy
  obtain ⟨a,b⟩ := max_le_iff.mp hy
  have h : 0 < x := by linarith
  have he : M + n*Real.log x ≤ (Real.log x)^2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    M*x^n ≤ Real.exp M * x^n := by
      gcongr
      linarith [Real.add_one_le_exp M]
    _ = Real.exp (M+n*Real.log x) := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log h]
    _ ≤ _ := Real.exp_le_exp.mpr he

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.logs
#print axioms XuGap.SeedBudget.slow
