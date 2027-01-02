import OriginalMarkedComplexGaussian944
/-! Exact original complex normalized density under physical scalar
coupling transport. The full partition including its PHASE changes
by moving y^-1 from precision to β/y, with no magnitude-only step. -/
namespace Step17Source.Occupied.Marked
open XuGap Matrix MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I][DecidableEq I]
theorem actualOldNativeComplexGaussianPrecisionScale432(Q:Matrix I I ℝ)(s:ℝ)(b:ℂ):
    originalComplexPartition944 (s•Q) b=originalComplexPartition944 Q (b*(s:ℂ)) ∧
      ∀z:I→ℝ,
      Complex.exp (-b*(originalRealQuadratic944 (s•Q) z:ℂ)/2)/originalComplexPartition944 (s•Q) b=
      Complex.exp (-(b*(s:ℂ))*(originalRealQuadratic944 Q z:ℂ)/2)/originalComplexPartition944 Q (b*(s:ℂ)):=by
  have he(z:I→ℝ):Complex.exp (-b*(originalRealQuadratic944 (s•Q) z:ℂ)/2)=
      Complex.exp (-(b*(s:ℂ))*(originalRealQuadratic944 Q z:ℂ)/2):=by
    have hq:originalRealQuadratic944 (s•Q) z=s*originalRealQuadratic944 Q z:=by
      simp [originalRealQuadratic944,Matrix.smul_mulVec,dotProduct_smul]
    rw [hq]
    push_cast
    congr 1
    ring
  have hz:originalComplexPartition944 (s•Q) b=originalComplexPartition944 Q (b*(s:ℂ)):=by
    unfold originalComplexPartition944
    simp_rw [he]
  exact ⟨hz,fun z=>by rw [he,hz]⟩
theorem actualOldNativeComplexGaussianPhysicalScale432(C:Matrix I I ℝ)(y:ℝ)(β:ℂ)(z:I→ℝ):
      Complex.exp (-β*(originalRealQuadratic944 (y⁻¹•C⁻¹) z:ℂ)/2)/originalComplexPartition944 (y⁻¹•C⁻¹) β=
      Complex.exp (-(β/(y:ℂ))*(originalRealQuadratic944 C⁻¹ z:ℂ)/2)/originalComplexPartition944 C⁻¹ (β/(y:ℂ)):=by
  simpa only [Complex.ofReal_inv,div_eq_mul_inv] using (actualOldNativeComplexGaussianPrecisionScale432 C⁻¹ y⁻¹ β).2 z
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeComplexGaussianPrecisionScale432
#print axioms Step17Source.Occupied.Marked.actualOldNativeComplexGaussianPhysicalScale432
