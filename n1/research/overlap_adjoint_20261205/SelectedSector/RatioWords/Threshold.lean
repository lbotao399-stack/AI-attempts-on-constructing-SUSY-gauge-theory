import RatioWords.Exponential

/-! Uniform choice of the comparison coupling for the actual numerical tests, with a fixed upper bound on the scaled complex coefficient. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Filter Topology
open WindowJets (loss discrepancy)
variable {g g₀ σ c D t T M B K S r : ℝ} {β : ℂ}

theorem late (hσ : 0 < σ) (hK : 0 < K) (M B S D c T : ℝ) :
    ∀ᶠ r : ℝ in atTop,
      let u := Real.sqrt (M * discrepancy σ (r/25) M B) * S
      let b := Real.sqrt ((D/c*((M*B)^2*T))*Real.exp (-(σ/50)*r)) +
        2 * Real.sqrt D * (u/(1-u)*(Real.sqrt M*S))
      u < 1 ∧ b ≤ 1 ∧ 16*b ≤ 1/(2*K) := by
  have x : Tendsto (fun r : ℝ => Real.exp (-(σ/50)*r)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq,← neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < σ/50))
  have u := (vanishes hσ M B).sqrt.mul_const S
  have v := (x.const_mul (D/c*((M*B)^2*T))).sqrt
  simp only [Real.sqrt_zero,zero_mul,mul_zero] at u v
  have b := v.add (((u.div (tendsto_const_nhds.sub u) (by norm_num : (1:ℝ)-0 ≠ 0)).mul_const
    (Real.sqrt M*S)).const_mul (2 * Real.sqrt D))
  simp only [zero_div,zero_mul,mul_zero,add_zero] at b
  have w := b.const_mul 16
  rw [mul_zero] at w
  filter_upwards [u.eventually_lt_const zero_lt_one,b.eventually_lt_const zero_lt_one,
    w.eventually_lt_const (by positivity : 0 < 1/(2*K))] with r h l y
  exact ⟨h,l.le,y.le⟩

theorem uniform (hσ : 0 < σ) (hK : 0 < K) (hc : 0 < c) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (M B D R : ℝ) :
    ∀ᶠ g₀ : ℝ in 𝓝[>] 0, ∀ r t g : ℝ, ∀ β : ℂ,
      (Real.log ((g₀^2)⁻¹))^2 / 2 ≤ r → c*g₀ ≤ g → ‖β*(g:ℂ)^2‖ ≤ D →
      0 ≤ t → t ≤ 1 →
      R ≤ r ∧ Reserve β g S M (M*discrepancy σ (r/25) M B)
        (t*(M*discrepancy σ (r/25) M B*T)) K := by
  obtain ⟨R',limit⟩ := eventually_atTop.mp (late hσ hK M B S D c T)
  filter_upwards [radii hσ (max R R'),self_mem_nhdsWithin] with g₀ h h0
  intro r t g β hr hg hβ ht lt
  obtain ⟨hle,hs⟩ := h r hr
  obtain ⟨he,hl,hw⟩ := limit r (le_of_max_le_right hle)
  have b := add_le_add (Real.sqrt_le_sqrt (price (M := M) (B := B) hc h0 hg hβ hs ht lt hT))
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (scale hc h0 hg hβ).2) (by norm_num : (0:ℝ) ≤ 2))
      (mul_nonneg (div_nonneg (mul_nonneg (Real.sqrt_nonneg (M*discrepancy σ (r/25) M B)) hS) (sub_nonneg.mpr he.le))
        (mul_nonneg (Real.sqrt_nonneg M) hS)))
  exact ⟨le_of_max_le_left hle,he,b.trans hl,
    (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 16)).trans hw⟩

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.late
#print axioms XuGap.RatioWords.uniform
