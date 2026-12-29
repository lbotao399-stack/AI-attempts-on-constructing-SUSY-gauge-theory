import XuGap.OriginalShortGaussianFourLinear851
import XuGap.OriginalMarkedGaussianChange944
import XuGap.OriginalMarkedGaussianPhysical944
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- Same original precision, true inverse and actual whitening matrix.
Exact four-source moment in the normalized original Gaussian, not a
second independently chosen covariance or factorized read. -/
theorem originalShortGaussianPhysicalFour851
    (Q C M:Matrix ι ι ℝ) (hC:Q*C=1) (hM:M.det≠0)
    (hQ:star M*Q*M=1) {κ:Type} (B:Matrix κ ι ℝ) (i j k l:κ):
    (∫ x:ι→ℝ,(B.mulVec x i)*(B.mulVec x j)*(B.mulVec x k)*(B.mulVec x l)*Real.exp (-originalRealQuadratic944 Q x/2))/
      (∫ x:ι→ℝ,Real.exp (-originalRealQuadratic944 Q x/2))=
       (B*C*B.transpose) i j*(B*C*B.transpose) k l+
       (B*C*B.transpose) i k*(B*C*B.transpose) j l+
       (B*C*B.transpose) i l*(B*C*B.transpose) j k:=by
  let f:=fun x:ι→ℝ=>(B.mulVec x i)*(B.mulVec x j)*(B.mulVec x k)*(B.mulVec x l)*Real.exp (-originalRealQuadratic944 Q x/2)
  let g:=fun x:ι→ℝ=>Real.exp (-originalRealQuadratic944 Q x/2)
  have hqm:=originalRealQuadraticMeas944 Q
  have hf:StronglyMeasurable f:=(by dsimp [f]; fun_prop : Measurable f).stronglyMeasurable
  have hg:StronglyMeasurable g:=(by dsimp [g]; fun_prop : Measurable g).stronglyMeasurable
  change (∫ x,f x)/(∫ x,g x)=_
  rw [←originalCommonGaussianRatio944 M hM f g hf hg]
  have h1:star M*(Q*M)=1:=by simpa [Matrix.mul_assoc] using hQ
  have h2:(Q*M)*star M=1:=Matrix.mul_eq_one_comm.mp h1
  have h3:Q*(M*star M)=1:=by simpa [Matrix.mul_assoc] using h2
  have h4:M*star M=C:=(Matrix.inv_eq_right_inv h3).symm.trans (Matrix.inv_eq_right_inv hC)
  have hMt:star M=M.transpose:=by ext a b; simp [Matrix.star_apply]
  rw [hMt] at h4
  have he(z:ι→ℝ):Real.exp (-originalRealQuadratic944 Q (M.toLin' z)/2)=
      originalShortGaussianDiagWeight851 (fun _=>1) z:=by
    unfold originalShortGaussianDiagWeight851
    rw [originalRealQuadraticCongr944,hQ,←Matrix.diagonal_one,
      originalRealQuadraticDiagonal944,←Real.exp_sum]
    congr 1
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [f,g,he,Matrix.toLin'_apply,Matrix.mulVec_mulVec]
  let A:=B*M
  have hn:(∫ z:ι→ℝ,(A.mulVec z i)*(A.mulVec z j)*(A.mulVec z k)*(A.mulVec z l)*originalShortGaussianDiagWeight851 (fun _=>1) z)=
    originalShortGaussianLinearRead851 (fun _=>1) [] [A i,A j,A k,A l]:=by
    unfold originalShortGaussianLinearRead851
    apply integral_congr_ae
    filter_upwards [] with z
    simp [originalShortGaussianLinearWord851,originalShortGaussianLinearForm851,originalShortGaussianDiagWord851,Matrix.mulVec,dotProduct]
    ring_nf
    simp
  have hd:(∫ z:ι→ℝ,originalShortGaussianDiagWeight851 (fun _=>1) z)=
    originalShortGaussianDiagRead851 (fun _:ι=>1) []:=by
    simpa [originalShortGaussianDiagWord851] using originalShortGaussianDiagRead_actual851 (ι:=ι) (fun _ :ι=> (1:ℝ)) []
  change (∫ z:ι→ℝ,(A.mulVec z i)*(A.mulVec z j)*(A.mulVec z k)*(A.mulVec z l)*_)/_=_
  rw [hn,hd,originalShortGaussianFourLinear851 _ (fun _=> by norm_num)]
  have hZ:originalShortGaussianDiagRead851 (fun _ :ι=> (1:ℝ)) []≠0:=by
    unfold originalShortGaussianDiagRead851 originalShortGaussianOneMoment851
    simp only [List.count_nil,pow_zero,one_mul]
    apply ne_of_gt
    apply Finset.prod_pos
    intro k _
    rw [integral_gaussian]
    positivity
  rw [mul_div_cancel_right₀ _ hZ]
  have hc(a b:κ):originalShortGaussianCov851 (fun _:ι=>1) (A a) (A b)=(B*C*B.transpose) a b:=by
    have hBC:A*A.transpose=B*C*B.transpose:=by
      dsimp [A]
      rw [Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [←Matrix.mul_assoc M M.transpose B.transpose,h4]
    rw [←hBC]
    simp [originalShortGaussianCov851,Matrix.mul_apply]
  simp only [hc]
#print axioms originalShortGaussianPhysicalFour851
end
end XuGap.NativeSchwartz
