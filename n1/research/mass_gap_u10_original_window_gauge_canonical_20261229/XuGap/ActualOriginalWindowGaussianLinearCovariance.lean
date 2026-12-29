import XuGap.ActualOriginalWindowGaussianLinearMoment
import XuGap.OriginalMarkedGaussianChange944
import XuGap.OriginalMarkedGaussianPhysical944
namespace XuGap
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- Exact finite Gaussian physical covariance of the literal original
quadratic form Q with its same chart Jacobian and normalizer. C is
proved equal to the transformed covariance, not supplied as a fitted
pair moment. The actual rooted cut positivity and precision remain
inputs from WindowStep. -/
theorem actualWindowGaussianLinearCovariance
    (Q C M:Matrix ι ι ℝ) (hC:Q*C=1) (hM:M.det≠0)
    (hQ:star M*Q*M=1) {κ:Type} (B:Matrix κ ι ℝ) (i j:κ):
    (∫ x:ι→ℝ,(B.mulVec x i)*(B.mulVec x j)*Real.exp (-originalRealQuadratic944 Q x/2))/
      (∫ x:ι→ℝ,Real.exp (-originalRealQuadratic944 Q x/2))= (B*C*B.transpose) i j:=by
  let f:=fun x:ι→ℝ=>(B.mulVec x i)*(B.mulVec x j)*Real.exp (-originalRealQuadratic944 Q x/2)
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
      ∏ k,Real.exp (-(1/2:ℝ)*(z k)^2):=by
    rw [originalRealQuadraticCongr944,hQ,←Matrix.diagonal_one,
      originalRealQuadraticDiagonal944,←Real.exp_sum]
    congr 1
    rw [←Finset.sum_neg_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [f,g,he,Matrix.toLin'_apply]
  simp_rw [Matrix.mulVec_mulVec]
  rw [actualWindowGaussianLinearMoment]
  have hZeq:=integral_fintype_prod_eq_prod ι (E:=fun _=>ℝ)
    (fun _ x=>Real.exp (-(1/2:ℝ)*x^2))
  rw [hZeq]
  rw [Matrix.transpose_mul]
  have hBC:(B*M)*(M.transpose*B.transpose)=B*C*B.transpose:=by
    simp only [Matrix.mul_assoc]
    rw [←Matrix.mul_assoc M M.transpose B.transpose,h4]
  rw [hBC]
  have hZ:(∏ _k:ι,∫ x:ℝ,Real.exp (-(1/2:ℝ)*x^2))≠0:=by
    apply ne_of_gt
    apply Finset.prod_pos
    intro k _
    rw [integral_gaussian]
    positivity
  exact mul_div_cancel_right₀ _ hZ
#print axioms actualWindowGaussianLinearCovariance
end
end XuGap
