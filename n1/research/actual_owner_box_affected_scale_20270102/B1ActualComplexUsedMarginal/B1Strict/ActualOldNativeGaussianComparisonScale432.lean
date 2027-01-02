import ActualOldNativeGaussianCovariancePartition432
/-! Same real covariance scaled by y/Re β, not a separately fitted law.
The precision has the literal reciprocal scaling used in the original
complex held Gaussian comparison. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeGaussianComparisonScale432(C:Matrix I I ℝ)(hC:C.PosDef)(y a:ℝ)(hy:0<y)(ha:0<a):
    let s:=y/a
    (s•C).PosDef ∧ (s•C)⁻¹=(a/y)•C⁻¹ ∧
      originalGaussianPartition944 ((s•C)⁻¹)=(Real.sqrt (2*Real.pi*s))^(Fintype.card I)*Real.sqrt C.det:=by
  intro s
  have hs:0<s:=div_pos hy ha
  refine ⟨hC.smul hs,?_,actualOldNativeGaussianCovariancePartition432 C hC s hs⟩
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)]
  have h:s*(a/y)=1:=by dsimp [s]; field_simp
  rw [h,one_smul]
theorem actualOldNativeGaussianComparisonQuadratic432(C:Matrix I I ℝ)(hC:C.PosDef)(y a:ℝ)(hy:0<y)(ha:0<a)(z:I→ℝ):
    let s:=y/a
    originalRealQuadratic944 ((s•C)⁻¹) z=(a/y)*originalRealQuadratic944 C⁻¹ z:=by
  intro s
  rw [(actualOldNativeGaussianComparisonScale432 C hC y a hy ha).2.1]
  simp [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianComparisonScale432

#print axioms Step17Source.Occupied.Marked.actualOldNativeGaussianComparisonQuadratic432
