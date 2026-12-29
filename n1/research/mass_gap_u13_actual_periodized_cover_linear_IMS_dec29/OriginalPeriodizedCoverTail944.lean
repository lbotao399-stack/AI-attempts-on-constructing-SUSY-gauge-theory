import Mathlib

/-! Original fixed-root periodization of true cover labels. Each raw
label has exactly one physical endpoint after projection; split
positive absolute envelopes before taking cancellations. Long paths
are selected by their actual lifted length, not physical endpoints. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalCoverTailBound944 {Γ:Type*}
    (d m:Γ→ℝ) (a b R M:ℝ) (hba:b≤a)
    (hm:∀ γ,0 ≤ m γ)
    (hs:Summable fun γ=>Real.exp (a*d γ)*m γ)
    (hM:(∑' γ,Real.exp (a*d γ)*m γ)≤M) :
    (∑' γ,if R≤d γ then Real.exp (b*d γ)*m γ else 0)
      ≤Real.exp (-(a-b)*R)*M := by
  classical
  let f:=fun γ=>if R≤d γ then Real.exp (b*d γ)*m γ else 0
  let g:=fun γ=>Real.exp (-(a-b)*R)*(Real.exp (a*d γ)*m γ)
  have hg:Summable g:=hs.mul_left _
  have hp:∀ γ,0 ≤ f γ:=by intro γ; have h0:=hm γ; unfold f; split <;> positivity
  have hd:∀ γ,f γ≤g γ:=by
    intro γ
    unfold f g
    split
    · rename_i h
      rw [←mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (hm γ)
      apply Real.exp_le_exp.mpr
      have hh:=mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hba)
      linarith
    · have h0:=hm γ; positivity
  have hf:Summable f:=Summable.of_nonneg_of_le hp hd hg
  calc
    _≤∑' γ,g γ:=hf.tsum_le_tsum hd hg
    _≤_:=by
      unfold g
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left hM (Real.exp_nonneg _)

theorem originalCoverEndpointPartition944 {Γ I:Type*} [Fintype I] [DecidableEq I]
    (q:Γ→I) (m:Γ→ℝ) (hm:∀ γ,0 ≤ m γ) (hs:Summable m) :
    (∑ i:I,∑' γ,if q γ=i then m γ else 0) = ∑' γ,m γ := by
  classical
  let f:=fun (i:I) γ=>if q γ=i then m γ else 0
  have hf:∀ i,Summable (f i):=by
    intro i
    exact Summable.of_nonneg_of_le (fun γ=>by have h0:=hm γ; unfold f;split <;> positivity)
      (fun γ=>by unfold f;split <;> simp_all) hs
  change ∑ i,∑' γ,f i γ = _
  rw [←Summable.tsum_finsetSum (fun i _=>hf i)]
  congr 1
  funext γ
  unfold f
  simp [Finset.sum_ite_eq]

/-- One actual physical endpoint assignment for each selected long
label. The row cost loses no torus volume multiplicity. -/
theorem originalPeriodizedLongRow944 {Γ I:Type*} [Fintype I] [DecidableEq I]
    (q:Γ→I) (d m:Γ→ℝ) (phys:I→ℝ)
    (a b R M:ℝ) (hb:0≤b) (hba:b≤a)
    (hm:∀ γ,0 ≤ m γ) (hphys:∀ γ,phys (q γ)≤d γ)
    (hs:Summable fun γ=>Real.exp (a*d γ)*m γ)
    (hM:(∑' γ,Real.exp (a*d γ)*m γ)≤M):
    (∑ i:I,∑' γ,if q γ=i ∧ R≤d γ then Real.exp (b*phys i)*m γ else 0)
      ≤Real.exp (-(a-b)*R)*M := by
  classical
  let f:=fun γ=>if R≤d γ then Real.exp (b*d γ)*m γ else 0
  let g:=fun γ=>Real.exp (-(a-b)*R)*(Real.exp (a*d γ)*m γ)
  have hg:Summable g:=hs.mul_left _
  have hfn:∀ γ,0 ≤ f γ:=by intro γ; have h0:=hm γ; unfold f; split <;> positivity
  have hfg:∀ γ,f γ≤g γ:=by
    intro γ
    unfold f g
    split
    · rename_i h
      rw [←mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (hm γ)
      apply Real.exp_le_exp.mpr
      have hh:=mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hba)
      linarith
    · have h0:=hm γ; positivity
  have hf:Summable f:=Summable.of_nonneg_of_le hfn hfg hg
  calc
    _≤∑ i:I,∑' γ,if q γ=i then f γ else 0:=by
      apply Finset.sum_le_sum
      intro i _
      let u:=fun γ=>if q γ=i ∧ R≤d γ then Real.exp (b*phys i)*m γ else 0
      let v:=fun γ=>if q γ=i then f γ else 0
      have hn:∀ γ,0 ≤ u γ:=by intro γ;have h0:=hm γ;unfold u;split <;> positivity
      have hvn:∀ γ,0 ≤ v γ:=by intro γ;unfold v;split <;> simp_all
      have hv:Summable v:=Summable.of_nonneg_of_le hvn
        (fun γ=>by unfold v;split <;> simp_all) hf
      have hle:∀ γ,u γ≤v γ:=by
        intro γ
        unfold u v f
        split
        · rename_i h
          rw [if_pos h.1,if_pos h.2]
          apply mul_le_mul_of_nonneg_right _ (hm γ)
          apply Real.exp_le_exp.mpr
          rw [←h.1]
          exact mul_le_mul_of_nonneg_left (hphys γ) hb
        · exact hvn γ
      exact (Summable.of_nonneg_of_le hn hle hv).tsum_le_tsum hle hv
    _=(∑' γ,f γ):=originalCoverEndpointPartition944 q f hfn hf
    _≤_:=originalCoverTailBound944 d m a b R M hba hm hs hM

#print axioms originalCoverTailBound944
#print axioms originalCoverEndpointPartition944
#print axioms originalPeriodizedLongRow944
end
end XuGap
