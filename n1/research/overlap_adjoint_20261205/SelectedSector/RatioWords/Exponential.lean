import RatioWords.Band

/-! Exact scale of the residual. The two exponential halves respectively pay the growing linear source and preserve smallness. -/
namespace XuGap.RatioWords
noncomputable section
open scoped BigOperators

open Filter Topology
open WindowJets (loss discrepancy)
variable {g g₀ σ c D t T M B K S r : ℝ} {β : ℂ}

theorem identity (σ r M B : ℝ) :
    M * discrepancy σ (r/25) M B = Real.exp (-(σ/50)*r)^2 * (M*B)^2 := by
  unfold discrepancy loss
  rw [pow_two,← Real.exp_add,show -(σ/50)*r + -(σ/50)*r = -σ*(r/25) by ring]
  ring

theorem price (hc : 0 < c) (h0 : 0 < g₀) (hg : c*g₀ ≤ g)
    (hβ : ‖β*(g:ℂ)^2‖ ≤ D) (hs : g₀⁻¹ * Real.exp (-(σ/50)*r) ≤ 1)
    (ht : 0 ≤ t) (lt : t ≤ 1) (hT : 0 ≤ T) :
    ‖-β*(g:ℂ)‖ * (t*(M*discrepancy σ (r/25) M B*T)) ≤
      (D/c*((M*B)^2*T))*Real.exp (-(σ/50)*r) := by
  have hd := (norm_nonneg _).trans hβ
  rw [identity]
  have w := scale hc h0 hg hβ
  calc
    _ ≤ (D/c*g₀⁻¹)*(1*(Real.exp (-(σ/50)*r)^2 * (M*B)^2*T)) :=
      mul_le_mul w.1 (mul_le_mul_of_nonneg_right lt (by positivity)) (by positivity) (by positivity)
    _ = (D/c*((M*B)^2*T))*Real.exp (-(σ/50)*r)*(g₀⁻¹ * Real.exp (-(σ/50)*r)) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hs

theorem vanishes (hσ : 0 < σ) (M B : ℝ) :
    Tendsto (fun r => M*discrepancy σ (r/25) M B) atTop (𝓝 0) := by
  have q := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (by positivity : 0 < σ/50))
  simpa only [Function.comp_def,id_eq,← neg_mul,zero_pow (by decide : 2 ≠ 0),zero_mul,identity] using
    ((q.pow 2).mul_const ((M*B)^2))

end
end XuGap.RatioWords
#print axioms XuGap.RatioWords.identity
#print axioms XuGap.RatioWords.price
#print axioms XuGap.RatioWords.vanishes
