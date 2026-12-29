import XuGap.OriginalMarkedComplexGaussian944

/-! Original Window Tree §4: changing an actual root-fixing linear
internal slice by invertible map M changes both the same quadratic
precision and the complete word. The determinant/Jacobian cancels
in the normalized Gaussian. Common chart identification itself is
an actual source condition, not an arbitrary new field fit. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]

theorem originalTreeSlicePartition944 (Q M:Matrix ι ι ℝ) (hM:M.det≠0) (b:ℂ):
    originalComplexPartition944 (ι:=ι) (star M * Q * M : Matrix ι ι ℝ) b =
      |M.det⁻¹| • originalComplexPartition944 (ι:=ι) Q b := by
  let f:=fun z:ι→ℝ=>Complex.exp (-b*(originalRealQuadratic944 (ι:=ι) Q z:ℂ)/2)
  have hQ:=originalRealQuadraticMeas944 Q
  have hf:StronglyMeasurable f:=by
    unfold f
    exact (by fun_prop:Measurable (fun z=>Complex.exp (-b*(originalRealQuadratic944 (ι:=ι) Q z:ℂ)/2))).stronglyMeasurable
  have h:=originalCommonComplexChange944 M hM f hf
  unfold f at h
  simp_rw [originalRealQuadraticCongr944 Q M] at h
  exact h

theorem originalTreeSliceWordIntegral944 (Q M:Matrix ι ι ℝ) (hM:M.det≠0) (b:ℂ)
    (f:(ι→ℝ)→ℂ) (hf:Measurable f):
    (∫ z:ι→ℝ,f (M.toLin' z)*Complex.exp (-b*(originalRealQuadratic944 (ι:=ι) (star M * Q * M : Matrix ι ι ℝ) z:ℂ)/2))=
      |M.det⁻¹| • (∫ z:ι→ℝ,f z*Complex.exp (-b*(originalRealQuadratic944 (ι:=ι) Q z:ℂ)/2)) := by
  let g:=fun z:ι→ℝ=>f z*Complex.exp (-b*(originalRealQuadratic944 (ι:=ι) Q z:ℂ)/2)
  have hQ:=originalRealQuadraticMeas944 Q
  have hg:StronglyMeasurable g:=by
    unfold g
    exact (hf.mul (by fun_prop)).stronglyMeasurable
  have h:=originalCommonComplexChange944 M hM g hg
  unfold g at h
  simp_rw [originalRealQuadraticCongr944 Q M] at h
  exact h

theorem originalTreeSliceNormalized944 (Q M:Matrix ι ι ℝ) (hM:M.det≠0) (b:ℂ)
    (f:(ι→ℝ)→ℂ) (hf:Measurable f):
    (∫ z:ι→ℝ,f (M.toLin' z)*Complex.exp (-b*(originalRealQuadratic944 (ι:=ι) (star M * Q * M : Matrix ι ι ℝ) z:ℂ)/2))/
      originalComplexPartition944 (ι:=ι) (star M * Q * M : Matrix ι ι ℝ) b =
    (∫ z:ι→ℝ,f z*Complex.exp (-b*(originalRealQuadratic944 (ι:=ι) Q z:ℂ)/2))/
      originalComplexPartition944 (ι:=ι) Q b := by
  rw [originalTreeSliceWordIntegral944 Q M hM b f hf,originalTreeSlicePartition944 Q M hM b]
  simp only [Complex.real_smul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (inv_ne_zero hM)))

#print axioms originalTreeSlicePartition944
#print axioms originalTreeSliceWordIntegral944
#print axioms originalTreeSliceNormalized944
end
end XuGap
