import XuGap.OriginalU06RNWardTestLimit851
namespace XuGap.NativeSchwartz
noncomputable section
open Filter Topology Finset
open scoped SchwartzMap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)

theorem originalU06RNColumnNormTendsto851 {f:SpaceTest} {g:ℕ→SpaceTest}
    (h:Tendsto g atTop (𝓝 f)) (j:ℕ):
    Tendsto (fun i=>(originalU06RNFullRegister851 M (g i)).cols j)
      atTop (𝓝 ((originalU06RNFullRegister851 M f).cols j)):=by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0:Tendsto (fun i=>-g i) atTop (𝓝 (-f)):=h.neg
  have ht:=(originalU06RNTestBudget_tendsto851 M h0 2 j).const_mul (2:ℝ)
  simp only [neg_sub_neg, mul_zero] at ht
  exact squeeze_zero (fun _=>norm_nonneg _) (fun i=>originalU06RNColumnNormDiff851 M (g i) f j) ht

variable {I:Type} (Mset:I→OriginalU06HeatFamily851 S) (s:Finset I)
 (cseq:ℕ→I→ℂ) (c:I→ℂ) {f:SpaceTest} {g:ℕ→SpaceTest}
 (h:Tendsto g atTop (𝓝 f)) (hc:∀ i∈s,Tendsto (fun n=>cseq n i) atTop (𝓝 (c i)))

include h hc in
theorem originalU06RNColumnFiniteLabelTendsto851 (j:ℕ):
    Tendsto (fun n=>∑ i∈s,cseq n i•(originalU06RNFullRegister851 (Mset i) (g n)).cols j) atTop
      (𝓝 (∑ i∈s,c i•(originalU06RNFullRegister851 (Mset i) f).cols j)):=by
  apply tendsto_finset_sum
  intro i hi
  exact (hc i hi).smul (originalU06RNColumnNormTendsto851 (Mset i) h j)

#print axioms originalU06RNColumnNormTendsto851
#print axioms originalU06RNColumnFiniteLabelTendsto851
end
end XuGap.NativeSchwartz
