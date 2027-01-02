import SeedBudget.Costs

/-! The full Corollary 10.4 loss consumes at most the specified positive fraction of the inner square, uniformly in the admissible bands. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

open Filter Topology
variable {g₀ g r t σ c M : ℝ} {β : ℂ}

variable (p : Comparison)

theorem annular (hM : 0 ≤ M) (hc : 0 < c) (hσ : 0 < σ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*r^6*(t^3+t*Real.exp (-σ*r)) ≤ c*t^2 := by
  filter_upwards [cubic p hM 6 (half_pos hc),tail p hM 6 (half_pos hc) hσ] with g₀ ht he
  intro g r t β b
  have h := mul_le_mul_of_nonneg_right (ht b) (sq_nonneg t)
  have e := mul_le_mul_of_nonneg_right (he b) b.size.le
  linarith only [h,e]

theorem log_cost :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      1 + Real.log (1/g) ≤ Real.log ((g₀^2)⁻¹) := by
  filter_upwards [logs.eventually (eventually_ge_atTop (2*(1-Real.log p.cg)))] with g₀ hx
  intro g r t β b
  have h := Real.log_le_log (mul_pos p.cg_pos b.pos) b.g_lo
  rw [Real.log_mul p.cg_pos.ne' b.pos.ne'] at h
  change 2*(1-Real.log p.cg) ≤ Real.log ((g₀^2)⁻¹) at hx
  rw [one_div,Real.log_inv,Real.log_inv,Real.log_pow]
  rw [Real.log_inv,Real.log_pow] at hx
  push_cast at *
  linarith only [h,hx]

theorem auxiliary (M : ℝ) (hc : 0 < c) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      M*(Real.log ((g₀^2)⁻¹))^9 ≤ β.re*c*t^2/2 := by
  have hδ := p.δ_pos
  have ht := p.ct_pos
  have hg := p.Cg_pos
  filter_upwards [low M 9 (show 0 < c/2*(p.δ*(p.ct/p.Cg)^2) by positivity)] with g₀ hx
  intro g r t β b
  refine hx.trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (Real.one_le_exp (sq_nonneg _)) (by decide : (2:ℕ) ≠ 0)) (by positivity))
    b.gain) (half_pos hc).le).trans ?_
  exact le_of_eq (by ring)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.annular
#print axioms XuGap.SeedBudget.log_cost
#print axioms XuGap.SeedBudget.auxiliary
