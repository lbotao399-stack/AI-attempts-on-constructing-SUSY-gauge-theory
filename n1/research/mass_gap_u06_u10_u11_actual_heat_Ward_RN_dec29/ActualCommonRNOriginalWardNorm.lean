import XuGap.ActualCommonRNNormWardBand
noncomputable section
open Filter Topology Set Finset
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {R:UnitResolution H}
  (Q:ActualRNDiagonalRegister R) (A B:ActualRNFullFieldRegister R)
  (hA:∀ j,A.cols j*R.band j=A.cols j) (hB:∀ j,B.cols j*R.band j=B.cols j)
  (hQ:∀ j,Q.col j*R.band j=Q.col j)

/-- In the ORIGINAL physical representation, the true weighted
full-output field bound and diagonal charge norm make each fixed
input-band product norm summable. No unbounded product is transferred. -/
theorem actualRNOriginalWardProduct_summable (j:ℕ):
    Summable (fun k=>Q.col k*R.band k*A.cols j):=by
  let r:=Q.m+2
  let C:=Q.K*A.L r*(1+(j:ℝ))^(A.M r)
  apply Summable.of_norm_bounded _ (square_weight_sum.mul_left C)
  intro k
  have h1:‖R.band k*A.cols j‖≤A.L r*(1+(j:ℝ))^(A.M r)/(1+(k:ℝ))^r:=by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact A.Lbound r j k
  rw [mul_assoc]
  refine (norm_mul_le _ _).trans ((mul_le_mul (Q.bound k) h1 (norm_nonneg _) (mul_nonneg Q.nonneg (by positivity))).trans_eq ?_)
  dsimp [C,r]
  rw [pow_add]
  field_simp
  ring

include hA hB hQ in
/-- The original exact full smooth local Ward identity, applied to the
literal original input band, proves the bounded residual tends to zero
in operator norm. This is the donor for canonical central RN transfer. -/
theorem actualRNOriginalWardNorm_ofExact (b:Bool)
    (hWard:gradedDiff Q.act A.act b=B.act) (j:ℕ):
    Tendsto (fun n:ℕ=>(∑ k∈range n,Q.col k*R.band k*A.cols j)-
      actualRNFieldParityScalar b•(A.cols j*Q.col j)-B.cols j) atTop (𝓝 0):=by
  have hEq:(∑' k,Q.col k*R.band k*A.cols j)-actualRNFieldParityScalar b•(A.cols j*Q.col j)-B.cols j=0:=by
    apply ContinuousLinearMap.ext
    intro v
    have hAs:A.cols j (R.band j v)=A.cols j v:=congrArg (fun T:H→L[ℂ]H=>T v) (hA j)
    have hQs:Q.col j (R.band j v)=Q.col j v:=congrArg (fun T:H→L[ℂ]H=>T v) (hQ j)
    have hBs:B.cols j (R.band j v)=B.cols j v:=congrArg (fun T:H→L[ℂ]H=>T v) (hB j)
    have hQb:R.band j (Q.col j v)=Q.col j v:=by rw [←ContinuousLinearMap.mul_apply,Q.diagonal,if_pos rfl]
    let x:R.smooth:=⟨R.band j v,R.band_smooth j v⟩
    have hAx:(A.act x:H)=A.cols j v:=(A.onBand j v).trans hAs
    have hQx:(Q.act x:H)=Q.col j v:=(Q.onBand j v).trans hQs
    have hBx:(B.act x:H)=B.cols j v:=(B.onBand j v).trans hBs
    have hAQ:(A.act (Q.act x):H)=A.cols j (Q.col j v):=by
      have hx:Q.act x=⟨R.band j (Q.col j v),R.band_smooth j _⟩:=by apply Subtype.ext;exact hQx.trans hQb.symm
      rw [hx,A.onBand,hQb]
    have hQA:(Q.act (A.act x):H)=(∑' k,Q.col k*R.band k*A.cols j) v:=by
      change (Q.act (A.act x):H)=(ContinuousLinearMap.apply ℂ H v) (∑' k,Q.col k*R.band k*A.cols j)
      rw [(ContinuousLinearMap.apply ℂ H v).map_tsum (actualRNOriginalWardProduct_summable Q A j)]
      change (∑' k,Q.col k (R.band k (A.act x)))=∑' k,(Q.col k*R.band k*A.cols j) v
      simp only [hAx,ContinuousLinearMap.mul_apply]
    have h:=congrArg (fun C:Module.End ℂ R.smooth=>(C x:H)) hWard
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.zero_apply,←hQA,←hAQ,←hBx]
    cases b <;> simp [gradedDiff,oddDiff,actualRNFieldParityScalar,Module.End.mul_apply] at h ⊢ <;> exact sub_eq_zero.mpr h
  have ht:=((actualRNOriginalWardProduct_summable Q A j).hasSum.tendsto_sum_nat.sub_const (actualRNFieldParityScalar b•(A.cols j*Q.col j))).sub_const (B.cols j)
  simpa only [hEq] using ht

#print axioms XuGap.actualRNOriginalWardProduct_summable
#print axioms XuGap.actualRNOriginalWardNorm_ofExact
end XuGap
