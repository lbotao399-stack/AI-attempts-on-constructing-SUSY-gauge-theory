import RatioWords.Marginal

/-! Section 7.2. The lower radius and coupling comparisons absorb an entire inverse comparison coupling. No polynomial upper bound on the large-field threshold is used. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Filter Topology
open WindowJets (loss discrepancy)
variable {g g₀ σ c D t T M B K S r : ℝ} {β : ℂ}

theorem radii (hσ : 0 < σ) (R : ℝ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r : ℝ, (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r →
      R ≤ r ∧ g₀⁻¹ * Real.exp (-(σ/50)*r) ≤ 1 := by
  have hb := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (-(max (max R 1) (25/σ))))
  filter_upwards [hb,self_mem_nhdsWithin] with g₀ h h0
  change Real.log g₀ ≤ _ at h
  change 0 < g₀ at h0
  intro r hr
  rw [Real.log_inv,Real.log_pow] at hr
  push_cast at hr
  have a : max (max R 1) (25/σ) ≤ -Real.log g₀ := by linarith
  obtain ⟨⟨hR,h1⟩,hc⟩ := (max_le_iff.trans (and_congr max_le_iff Iff.rfl)).mp a
  rw [div_le_iff₀ hσ] at hc
  refine ⟨by nlinarith only [hR,h1,hr],?_⟩
  rw [← Real.exp_log (inv_pos.mpr h0),← Real.exp_add,Real.exp_le_one_iff,Real.log_inv]
  nlinarith only [mul_le_mul_of_nonneg_right hc (show 0 ≤ -Real.log g₀ by linarith),
    mul_le_mul_of_nonneg_right hr hσ.le]

theorem scale (hc : 0 < c) (h0 : 0 < g₀) (hg : c*g₀ ≤ g)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ D) : ‖-β*(g:ℂ)‖ ≤ D/c*g₀⁻¹ ∧ ‖β*(g:ℂ)^2/2‖ ≤ D := by
  have pg := (mul_pos hc h0).trans_le hg
  have hb := (norm_nonneg _).trans hβ
  refine ⟨?_,?_⟩
  · rw [← div_eq_mul_inv,div_div,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans ?_
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pg] at hβ
    rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pg,mul_assoc,← pow_two]
    exact hβ
  rw [norm_div,Complex.norm_ofNat]
  linarith

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.radii
#print axioms XuGap.RatioWords.scale
