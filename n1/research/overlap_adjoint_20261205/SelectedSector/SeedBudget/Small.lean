import SeedBudget.Delay

/-! A small comparison coupling absorbs every fixed power of the threshold, even with a fixed polynomial of the localization scale. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Filter Topology

theorem threshold (q : ℕ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, g₀*(Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2))^q ≤ 1 := by
  have hh := (Real.tendsto_exp_div_pow_atTop 2).comp (Real.tendsto_log_atTop.comp logs)
  filter_upwards [self_mem_nhdsWithin,logs.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp logs).eventually (eventually_ge_atTop 1),
    hh.eventually (eventually_ge_atTop (2*(q:ℝ)))] with g₀ hg hx hy hb
  let x := Real.log ((g₀^2)⁻¹)
  change 0 < g₀ at hg
  change 1 ≤ x at hx
  change 1 ≤ Real.log x at hy
  change 2*(q:ℝ) ≤ Real.exp (Real.log x) / (Real.log x)^2 at hb
  rw [Real.exp_log (by linarith : 0 < x),le_div_iff₀ (pow_pos (by linarith : 0 < Real.log x) _)] at hb
  have e : x = -(2*Real.log g₀) := by unfold x; rw [Real.log_inv,Real.log_pow]; norm_num
  change g₀*(Real.exp ((Real.log x)^2))^q ≤ 1
  rw [← Real.exp_nat_mul,← Real.exp_log hg,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [e,hb]

theorem small (M : ℝ) (n q : ℕ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, M*(Real.log ((g₀^2)⁻¹))^n*g₀*
      (Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2))^q ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin,slow M n,threshold (q+1)] with g₀ h0 hs ht
  change 0 < g₀ at h0
  rw [pow_succ] at ht
  refine le_trans ?_ ht
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs h0.le)
    (pow_nonneg (Real.exp_nonneg _) q)).trans ?_
  exact le_of_eq (by ring)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.threshold
#print axioms XuGap.SeedBudget.small
