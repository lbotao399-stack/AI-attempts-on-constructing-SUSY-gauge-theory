import XuGap.OriginalPeriodizedCoverTail944
import Mathlib

/-! Fixed finite physical canonical word roster. Countable original
labeled coefficient expansion regroups exactly to finite coefficients
without increasing its weighted l1 budget. No new source terms
or estimates inferred from finite dimensionality. -/
namespace XuGap
open scoped BigOperators
noncomputable section
variable {Γ I:Type*} [Fintype I] [DecidableEq I]

def originalRegroupWord944 (q:Γ→I) (c:Γ→ℂ) (i:I):ℂ:=
  ∑' γ,if q γ=i then c γ else 0

theorem originalRegroupWeighted944 (q:Γ→I) (c:Γ→ℂ) (w:I→ℝ)
    (hw:∀ i,1≤w i)
    (hs:Summable fun γ=>w (q γ)*‖c γ‖):
    ∑ i:I,w i*‖originalRegroupWord944 q c i‖ ≤ ∑' γ,w (q γ)*‖c γ‖ := by
  classical
  let m:=fun γ=>w (q γ)*‖c γ‖
  have hm:∀ γ,0 ≤ m γ:=fun γ=>mul_nonneg (zero_le_one.trans (hw _)) (norm_nonneg _)
  have hc:Summable (fun γ=>‖c γ‖):=Summable.of_nonneg_of_le
    (fun _=>norm_nonneg _) (fun γ=>le_mul_of_one_le_left (norm_nonneg _) (hw _)) hs
  calc
    _≤∑ i:I,∑' γ,if q γ=i then m γ else 0:=by
      apply Finset.sum_le_sum
      intro i _
      let f:=fun γ=>if q γ=i then c γ else 0
      let g:=fun γ=>if q γ=i then ‖c γ‖ else 0
      have hg:Summable g:=Summable.of_nonneg_of_le (fun γ=>by unfold g; split <;> positivity)
        (fun γ=>by unfold g; split <;> simp_all) hc
      have he:∀ γ,‖f γ‖=g γ:=by
        intro γ
        unfold f g
        split <;> simp_all
      have hf:Summable (fun γ=>‖f γ‖):=by simp_rw [he];exact hg
      have hnorm:‖∑' γ,f γ‖≤∑' γ,g γ:=by
        simpa only [he] using norm_tsum_le_tsum_norm hf
      unfold originalRegroupWord944
      calc
        _≤w i*(∑' γ,g γ):=mul_le_mul_of_nonneg_left hnorm (zero_le_one.trans (hw i))
        _=_:=by
          rw [←tsum_mul_left]
          congr 1
          funext γ
          unfold g m
          split
          · rename_i h
            rw [h]
          · simp
    _=_:=originalCoverEndpointPartition944 q m hm hs

theorem originalRegroupEvaluation944 (q:Γ→I) (c:Γ→ℂ) (r:I→ℂ)
    (hs:Summable fun γ=>‖c γ‖):
    (∑ i:I,originalRegroupWord944 q c i*r i) = ∑' γ,c γ*r (q γ):=by
  classical
  let f:=fun (i:I) γ=>(if q γ=i then c γ else 0)*r i
  have hf:∀ i,Summable (f i):=by
    intro i
    have hs0:Summable fun γ=>‖if q γ=i then c γ else 0‖:=by
      apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hs
      intro γ
      split <;> simp
    exact hs0.of_norm.mul_right _
  unfold originalRegroupWord944
  simp_rw [←tsum_mul_right]
  change (∑ i:I,∑' γ,f i γ)=_
  rw [←Summable.tsum_finsetSum (fun i _=>hf i)]
  congr 1
  funext γ
  unfold f
  simp [ite_mul,Finset.sum_ite_eq]

#print axioms originalRegroupWeighted944
#print axioms originalRegroupEvaluation944
end
end XuGap
