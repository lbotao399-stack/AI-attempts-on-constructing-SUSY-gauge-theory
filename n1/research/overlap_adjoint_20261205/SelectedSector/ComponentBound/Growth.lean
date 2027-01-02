import ComponentBound.Marked

/-! A common delay for polynomial costs, independent of the actual selected set or the period. The threshold uses the physical ratio of the cutoff to the coupling. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open Filter Topology SeedBudget
variable {p : Comparison} {g₀ g r t K μ η : ℝ} {β : ℂ}

theorem gain (b : Band p g₀ g r t β) :
    (p.ct/p.Cg)^2 * Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2) ≤ (t/g)^2 := by
  have hg := b.coupling
  have ht := p.ct_pos
  have he := p.Cg_pos
  let S := Real.exp ((Real.log (Real.log ((g₀^2)⁻¹)))^2)
  have hs : 0 < S := Real.exp_pos _
  have h : p.ct/p.Cg*S ≤ t/g := by
    rw [le_div_iff₀ hg]
    calc
      _ ≤ p.ct/p.Cg*S*(p.Cg*g₀) := by gcongr; exact b.g_hi
      _ = p.ct*g₀*S := by field_simp
      _ ≤ t := b.t_lo
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (le_self_pow₀ (Real.one_le_exp (sq_nonneg _)) (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)

theorem square (p : Comparison) (A : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      A*(Real.log ((g₀^2)⁻¹))^k ≤ c*(t/g)^2 := by
  have ht := p.ct_pos
  have he := p.Cg_pos
  filter_upwards [low A k (show 0 < c*(p.ct/p.Cg)^2 by positivity)] with g₀ h
  intro g r t β b
  rw [mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (gain b) hc.le)

theorem threshold (p : Comparison) (A : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ {g r t : ℝ} {β : ℂ}, Band p g₀ g r t β →
      A*(Real.log ((g₀^2)⁻¹))^k ≤ c*(t/(32*g))^2 := by
  filter_upwards [square p A k (show 0 < c/32^2 by positivity)] with g₀ h
  intro g r t β b
  refine (h b).trans_eq ?_
  have hg := b.coupling
  field_simp

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.gain
#print axioms XuGap.ComponentBound.square
#print axioms XuGap.ComponentBound.threshold
