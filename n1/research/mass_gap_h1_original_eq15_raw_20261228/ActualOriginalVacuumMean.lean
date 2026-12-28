import XuGap.ActualOriginalUniformColumn
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (S : JointSpectrum H) (e : ℕ→ℝ) (hp : ∀ i,0<e i)
variable (G : ℕ→Module.End ℂ S.resolution.smooth)
variable (Ω : S.resolution.smooth) (hΩ : S.cut 0 Ω=Ω)
variable (htail : ∀ (m:ℕ) (δ:ℝ),0<δ→∃ N:ℕ,∀ n k,N≤n→N≤k→∀ i v,
      ‖originalNativeFieldBlock S e G n m i v-originalNativeFieldBlock S e G k m i v‖≤δ*‖v‖)

include hp hΩ htail in
theorem actualOriginalVacuumNorm_zero (hCut : ∀ n:ℕ,Tendsto
    (fun i=>‖originalNativeFieldBlock S e G n 0 i Ω‖) atTop (𝓝 0)) :
    Tendsto (fun i=>‖(G i Ω:H)‖) atTop (𝓝 0) := by
  have heq (i:ℕ) : originalUncutColumn S e G 0 i Ω=(G i Ω:H) := by
    change (G i (originalSmoothCut S (e i*((0:ℕ):ℝ)) Ω):H)=_
    rw [Nat.cast_zero,mul_zero,show originalSmoothCut S 0 Ω=Ω from Subtype.ext hΩ]
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  let η := δ/(2*(1+‖(Ω:H)‖))
  have hη : 0<η := by unfold η; positivity
  obtain ⟨N,hN⟩ := originalNativeColumn_tail S e hp G htail 0 η hη
  filter_upwards [(hCut N).eventually (gt_mem_nhds (by positivity:0<δ/2))] with i hi
  have h := hN N le_rfl i (Ω:H)
  rw [heq] at h
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  have hh := norm_sub_norm_le (G i Ω:H) (originalNativeFieldBlock S e G N 0 i Ω)
  have hsmall : η*‖(Ω:H)‖≤δ/2 := by
    unfold η
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<2*(1+‖(Ω:H)‖))).2
    nlinarith
  linarith

include hp hΩ htail in
theorem actualOriginalVacuumMean_zero (hCut : ∀ n:ℕ,Tendsto
    (fun i=>‖originalNativeFieldBlock S e G n 0 i Ω‖) atTop (𝓝 0)) :
    Tendsto (fun i=>‖(G i Ω:H)‖^2) atTop (𝓝 0) := by
  simpa only [zero_pow (by norm_num : (2:ℕ)≠0)] using (actualOriginalVacuumNorm_zero S e hp G Ω hΩ htail hCut).pow 2

#print axioms XuGap.ActualUltraPreHilbert.actualOriginalVacuumNorm_zero
#print axioms XuGap.ActualUltraPreHilbert.actualOriginalVacuumMean_zero
end ActualUltraPreHilbert
end XuGap