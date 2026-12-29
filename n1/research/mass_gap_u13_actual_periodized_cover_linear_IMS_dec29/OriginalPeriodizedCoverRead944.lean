import XuGap.OriginalPeriodizedCoverTail944

/-! Actual assembled physical periodized row: norm of sum of true
ordered lifted labels bounded before combining coincident endpoints.
Long-label source envelope supplied by original stationary path
coefficient estimates. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalPeriodizedLongRead944 {Γ I E:Type*}
    [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [CompleteSpace E]
    (q:Γ→I) (d m:Γ→ℝ) (phys:I→ℝ) (F:Γ→E)
    (a b R M:ℝ) (hb:0≤b) (hba:b≤a)
    (hd:∀ γ,0 ≤ d γ) (hm:∀ γ,0 ≤ m γ) (hphys:∀ γ,phys (q γ)≤d γ)
    (hF:∀ γ,Real.exp (a*d γ)*‖F γ‖≤Real.exp (a*d γ)*m γ)
    (hs:Summable fun γ=>Real.exp (a*d γ)*m γ)
    (hM:(∑' γ,Real.exp (a*d γ)*m γ)≤M) :
    (∑ i:I,Real.exp (b*phys i)*‖∑' γ,if q γ=i ∧ R≤d γ then F γ else 0‖)
      ≤Real.exp (-(a-b)*R)*M := by
  classical
  have hF' : ∀ γ,‖F γ‖ ≤ m γ:=fun γ=>
    (mul_le_mul_left (Real.exp_pos (a*d γ))).mp (hF γ)
  have hnphys : ∀ i, Summable (fun γ=>if q γ=i ∧ R≤d γ then Real.exp (b*phys i)*m γ else 0) := by
    intro i
    apply Summable.of_nonneg_of_le _ _ hs
    · intro γ; split <;> (have h0:=hm γ; positivity)
    · intro γ
      split
      · rename_i h
        apply mul_le_mul_of_nonneg_right _ (hm γ)
        apply Real.exp_le_exp.mpr
        calc
          b*phys i=b*phys (q γ):=by rw [h.1]
          _≤b*d γ:=mul_le_mul_of_nonneg_left (hphys γ) hb
          _≤a*d γ:=mul_le_mul_of_nonneg_right hba (hd γ)
      · have hh:=hm γ; positivity
  calc
    _≤∑ i:I,∑' γ,if q γ=i ∧ R≤d γ then Real.exp (b*phys i)*m γ else 0:=by
      apply Finset.sum_le_sum
      intro i _
      let G:=fun γ=>if q γ=i ∧ R≤d γ then F γ else (0:E)
      let H:=fun γ=>if q γ=i ∧ R≤d γ then m γ else 0
      have hH:Summable H:=by
        have h:= (hnphys i).mul_left (Real.exp (-b*phys i))
        convert h using 1
        funext γ
        unfold H
        split
        · rename_i h'
          rw [←mul_assoc,←Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero,one_mul]
        · rename_i h'
          simp [h']
      have hHn:∀ γ,0≤H γ:=by
        intro γ; have h0:=hm γ; unfold H;split <;> positivity
      have hle:∀ γ,‖G γ‖≤H γ:=by
        intro γ;unfold G H;split <;> simp_all
      have hG:Summable (fun γ=>‖G γ‖):=
        Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hle hH
      have ht:‖∑' γ,G γ‖≤∑' γ,H γ:=
        (norm_tsum_le_tsum_norm hG).trans (hG.tsum_le_tsum hle hH)
      calc
        _≤Real.exp (b*phys i)*(∑' γ,H γ):=mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)
        _=_:=by
          rw [←tsum_mul_left]
          congr 1
          funext γ
          unfold H
          split <;> simp_all
    _≤_:=originalPeriodizedLongRow944 q d m phys a b R M hb hba hm hphys hs hM

#print axioms originalPeriodizedLongRead944
end
end XuGap
