import ChargeLimit.DiskJetTaylor

/-! Absolute convergence to the function inside the common half-radius. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.DiskJet

variable {f : ℂ → ℂ} {L r M a b : ℝ} {z : ℂ}

lemma Region.term (h : Region f L r M) (z : ℂ) (n : ℕ) :
    ‖z^n * coefficient f n‖ ≤ M * ((2/r)*(L*‖z‖))^n := by
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left (h.coefficient_norm _) (by positivity)).trans_eq ?_
  simp only [mul_pow]
  ring

theorem Region.series (h : Region f L r M) (hz : L * ‖z‖ < r/2) :
    HasSum (fun n : ℕ => z^n * coefficient f n) (f z) := by
  have hr := h.radius
  have hl := h.length
  have ha : 0 ≤ (2/r)*(L*‖z‖) := by positivity
  have hb : (2/r)*(L*‖z‖) < 1 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hr]
    linarith only [hz]
  have hs := ((summable_geometric_of_lt_one ha hb).mul_left M).of_norm_bounded (h.term z)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one ha hb).const_mul M
  rw [mul_zero] at ht
  have he : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, z^k * coefficient f k)
      atTop (𝓝 (f z)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
    rw [norm_sub_rev]
    exact h.taylor n (hz.trans (half_lt_self hr))
  have hu := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat he
  exact hu ▸ hs.hasSum

theorem Region.cubic (h : Region f L r 1) (h0 : f 0 = 0)
    {q : ℂ} (hc : Second f q) (hz : L * ‖z‖ < r) :
    ‖q‖ ≤ (2/r)^2 * L^2 ∧ ‖f z - z^2 * q‖ ≤ (2/r)^3 * (L*‖z‖)^3 := by
  obtain ⟨h1,h2⟩ := match_terms h h0 hc
  have e₀ : coefficient f 0 = 0 := h0
  have e₁ : coefficient f 1 = 0 := h1
  have e₂ : coefficient f 2 = q := h2
  constructor
  · simpa only [e₂,one_mul,mul_pow] using h.coefficient_norm 2
  simpa only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,e₀,e₁,e₂,
    mul_zero,zero_add,one_mul,mul_pow] using h.taylor 3 hz

end ChargeLimit.DiskJet
