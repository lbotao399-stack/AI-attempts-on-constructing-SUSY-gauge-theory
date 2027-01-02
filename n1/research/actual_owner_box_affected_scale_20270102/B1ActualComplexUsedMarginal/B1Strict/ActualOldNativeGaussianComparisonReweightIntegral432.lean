import ActualOldNativeGaussianComparisonScale432
import ActualOldNativeGaussianIntegralNormalize432
/-! Exact same-law change from the original positive C Gaussian to
s C, s=y/Re β. The partition ratio is included once. No new fit,
no arbitrary comparison covariance or absolute analytic replacement. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
theorem actualOldNativeGaussianComparisonPartitionRatio432(C:Matrix I I ℝ)(hC:C.PosDef)(s:ℝ)(hs:0<s):
    originalGaussianPartition944 ((s•C)⁻¹)=(Real.sqrt s)^(Fintype.card I)*originalGaussianPartition944 C⁻¹:=by
  rw [actualOldNativeGaussianCovariancePartition432 C hC s hs]
  have h:=actualOldNativeGaussianCovariancePartition432 C hC 1 (by norm_num)
  simp only [one_smul,mul_one] at h
  rw [h,Real.sqrt_mul (by positivity :0≤2*Real.pi),mul_pow]
  ring

theorem actualOldNativeGaussianComparisonReweightIntegral432(C:Matrix I I ℝ)(hC:C.PosDef)(y a:ℝ)(hy:0<y)(ha:0<a)(f:(I→ℝ)→E):
    let s:=y/a
    (∫ z,Real.exp (originalRealQuadratic944 C⁻¹ z/2) • f z ∂originalGaussianMeasure944 C⁻¹)=
    (Real.sqrt s)^(Fintype.card I) •
      (∫ z,Real.exp ((a/y)*originalRealQuadratic944 C⁻¹ z/2) • f z ∂originalGaussianMeasure944 ((s•C)⁻¹)):=by
  intro s
  have hs:0<s:=div_pos hy ha
  have hP:(s•C).PosDef:=hC.smul hs
  have h0:=actualOldNativeGaussianIntegrandReweight432 C⁻¹ hC.inv f
  have h1:=actualOldNativeGaussianIntegrandReweight432 ((s•C)⁻¹) hP.inv f
  have hq(z:I→ℝ):originalRealQuadratic944 ((s•C)⁻¹) z=(a/y)*originalRealQuadratic944 C⁻¹ z:=
    actualOldNativeGaussianComparisonQuadratic432 C hC y a hy ha z
  simp_rw [hq] at h1
  rw [actualOldNativeGaussianComparisonPartitionRatio432 C hC s hs] at h1
  have h:=h0.symm.trans h1
  rw [mul_comm ((Real.sqrt s)^(Fintype.card I)),←smul_smul] at h
  have hZ:=originalGaussianPartitionPositive944 C⁻¹ hC.inv
  exact (smul_right_injective E hZ.ne') h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianComparisonPartitionRatio432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianComparisonReweightIntegral432
