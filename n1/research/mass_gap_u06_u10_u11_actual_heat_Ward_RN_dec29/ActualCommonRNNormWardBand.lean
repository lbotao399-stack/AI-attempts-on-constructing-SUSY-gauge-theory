import XuGap.ActualCommonRNOperators8FromBands
noncomputable section
open Filter Topology Set Finset
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R:UnitResolution H}

/-- Each physical full-output field really acts by its literal column
on the corresponding actual energy band (not just its cut corner). -/
theorem ActualRNFullFieldRegister.onBand (A:ActualRNFullFieldRegister R) (j:ℕ) (v:H):
    (A.act ⟨R.band j v,R.band_smooth j v⟩:H)=A.cols j (R.band j v):=by
  change (∑' k,A.cols k (R.band k (R.band j v)))=_
  have h:∀ k:ℕ,A.cols k (R.band k (R.band j v))=if k=j then A.cols j (R.band j v) else 0:=by
    intro k
    rw [R.diagonal]
    split <;> rename_i hk
    · subst k; simp
    · simp
  simp_rw [h]
  simp

theorem ActualRNDiagonalRegister.onBand (Q:ActualRNDiagonalRegister R) (j:ℕ) (v:H):
    (Q.act ⟨R.band j v,R.band_smooth j v⟩:H)=Q.col j (R.band j v):=by
  change (∑' k,Q.col k (R.band k (R.band j v)))=_
  have h:∀ k:ℕ,Q.col k (R.band k (R.band j v))=if k=j then Q.col j (R.band j v) else 0:=by
    intro k
    rw [R.diagonal]
    split <;> rename_i hk
    · subst k; simp
    · simp
  simp_rw [h]
  simp

/-- Norm convergence of the exact actual central product columns is a
strict finite-band Ward receiver; no separately assumed selected Ward.
The point is to use the termwise original RN norm algebra, not to move
an unbounded operator through an unverified direct integral. -/
theorem actualRNNormWardBand (Q:ActualRNDiagonalRegister R) (A B:ActualRNFullFieldRegister R)
    (b:Bool) (j:ℕ)
    (hNorm:Tendsto (fun n:ℕ=>(∑ k∈range n,Q.col k*R.band k*A.cols j)-
      actualRNFieldParityScalar b•(A.cols j*Q.col j)-B.cols j) atTop (𝓝 0))
    (v:H):gradedDiff Q.act A.act b ⟨R.band j v,R.band_smooth j v⟩=B.act ⟨R.band j v,R.band_smooth j v⟩:=by
  let x:R.smooth:=⟨R.band j v,R.band_smooth j v⟩
  have hAx:(A.act x:H)=A.cols j (R.band j v):=A.onBand j v
  have hQx:(Q.act x:H)=Q.col j (R.band j v):=Q.onBand j v
  have hBx:(B.act x:H)=B.cols j (R.band j v):=B.onBand j v
  have hQBand:R.band j (Q.col j (R.band j v))=Q.col j (R.band j v):=by
    rw [←ContinuousLinearMap.mul_apply,Q.diagonal,if_pos rfl]
  have hQA:Tendsto (fun n:ℕ=>∑ k∈range n,Q.col k (R.band k (A.cols j (R.band j v)))) atTop (𝓝 (Q.act (A.act x):H)):=by
    change Tendsto _ atTop (𝓝 (∑' k,Q.col k (R.band k (A.act x))))
    rw [hAx]
    simpa only [hAx] using (actualRNFieldColumn_summable R Q.col Q.m Q.K Q.nonneg Q.bound (A.act x)).hasSum.tendsto_sum_nat
  have hAQ:(A.act (Q.act x):H)=A.cols j (Q.col j (R.band j v)):=by
    have hx:Q.act x=⟨R.band j (Q.col j (R.band j v)),R.band_smooth j _⟩:=by
      apply Subtype.ext
      exact hQx.trans hQBand.symm
    rw [hx,A.onBand,hQBand]
  have hEval:Tendsto (fun n:ℕ=>((∑ k∈range n,Q.col k*R.band k*A.cols j)-actualRNFieldParityScalar b•(A.cols j*Q.col j)-B.cols j) (R.band j v)) atTop (𝓝 (0:H)):=by
    exact (ContinuousLinearMap.apply ℂ H (R.band j v)).continuous.continuousAt.tendsto.comp hNorm
  have he:∀ n:ℕ,((∑ k∈range n,Q.col k*R.band k*A.cols j)-actualRNFieldParityScalar b•(A.cols j*Q.col j)-B.cols j) (R.band j v)=
      (∑ k∈range n,Q.col k (R.band k (A.cols j (R.band j v))))-actualRNFieldParityScalar b•(A.act (Q.act x):H)-(B.act x:H):=by
    intro n
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,hAQ,hBx]
  have h0:(Q.act (A.act x):H)-actualRNFieldParityScalar b•(A.act (Q.act x):H)-(B.act x:H)=0:=
    tendsto_nhds_unique ((hQA.sub_const _).sub_const _) (hEval.congr' (Eventually.of_forall he))
  apply Subtype.ext
  change (gradedDiff Q.act A.act b x:H)=(B.act x:H)
  cases b
  · simp [gradedDiff,oddDiff,actualRNFieldParityScalar] at h0 ⊢
    exact sub_eq_zero.mp h0
  · simp [gradedDiff,actualRNFieldParityScalar] at h0 ⊢
    exact sub_eq_zero.mp h0

#print axioms XuGap.ActualRNFullFieldRegister.onBand
#print axioms XuGap.ActualRNDiagonalRegister.onBand
#print axioms XuGap.actualRNNormWardBand
end XuGap
