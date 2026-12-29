import XuGap.OriginalMarkedJoinedActualMarginal944

/-! The physical coordinate roster may be split by the actual
component partition without changing its Gaussian measure. This is
the genuine finite Lebesgue reindex of one selected covariance. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix MeasureTheory
open XuGap.Sprint19
open scoped BigOperators
variable {I I' G R:Type} [Fintype I] [DecidableEq I]
 [Fintype I'] [DecidableEq I'] [DecidableEq G] [Fintype R]

omit [DecidableEq I] [DecidableEq I'] [DecidableEq G] [Fintype R] in
theorem originalJoinedQuadraticReindex944 (Q:Matrix I I ℝ) (e:I'≃I) (x:I'→ℝ):
    originalRealQuadratic944 (Q.submatrix e e) x=
      originalRealQuadratic944 Q (fun i=>x (e.symm i)):=by
  unfold originalRealQuadratic944
  simp only [star_trivial,Matrix.mulVec,dotProduct,Matrix.submatrix_apply]
  let y:=fun i:I=>x (e.symm i)
  change (∑ i:I',x i*∑ j:I',Q (e i) (e j)*x j)=∑ i:I,y i*∑ j:I,Q i j*y j
  calc
    _=∑ i:I',y (e i)*∑ j:I',Q (e i) (e j)*y (e j):=by simp [y]
    _=∑ i:I',y (e i)*∑ j:I,Q (e i) j*y j:=by
      apply Finset.sum_congr rfl
      intro i _
      rw [Equiv.sum_comp e (fun j=>Q (e i) j*y j)]
    _=_:=Equiv.sum_comp e (fun i=>y i*∑ j:I,Q i j*y j)

omit [DecidableEq I] [DecidableEq I'] [DecidableEq G] [Fintype R] in
theorem originalJoinedPartitionReindex944 (Q:Matrix I I ℝ) (e:I'≃I) (b:ℂ):
    originalComplexPartition944 (Q.submatrix e e) b=originalComplexPartition944 Q b:=by
  unfold originalComplexPartition944
  simp_rw [originalJoinedQuadraticReindex944 Q e]
  let F:=fun x:I→ℝ=>Complex.exp (-b*(originalRealQuadratic944 Q x:ℂ)/2)
  change (∫ x:I'→ℝ,F (fun i=>x (e.symm i)))=(∫ x:I→ℝ,F x)
  have hE(x:I'→ℝ):MeasurableEquiv.piCongrLeft (fun _ : I=>ℝ) e x=(fun i=>x (e.symm i)):=by
    funext i
    obtain ⟨j,rfl⟩:=e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply,e.symm_apply_apply]
  simpa only [hE] using (volume_measurePreserving_piCongrLeft (fun _ : I=>ℝ) e).integral_comp' F

theorem originalJoinedActualReindexDensity944 (w:Windows I G) (A:Rows G R)
    (e:I'≃I) (b:ℂ) (x:I'→ℝ):
    originalJoinedDensity944 ((originalJoinedSubwindows944 w e.toEmbedding).cov A)⁻¹ b x=
      originalJoinedDensity944 (w.cov A)⁻¹ b (fun i=>x (e.symm i)):=by
  rw [originalJoinedSubCov944]
  change originalJoinedDensity944 ((w.cov A).submatrix e e)⁻¹ b x=_
  rw [Matrix.inv_submatrix_equiv]
  unfold originalJoinedDensity944
  rw [originalJoinedQuadraticReindex944,originalJoinedPartitionReindex944]

theorem originalJoinedActualReindexIntegral944 (w:Windows I G) (A:Rows G R)
    (e:I'≃I) (b:ℂ) (F:(I→ℝ)→ℂ):
    (∫ x:I'→ℝ,originalJoinedDensity944 ((originalJoinedSubwindows944 w e.toEmbedding).cov A)⁻¹ b x *
      F (fun i=>x (e.symm i))) =
      ∫ x:I→ℝ,originalJoinedDensity944 (w.cov A)⁻¹ b x*F x:=by
  simp_rw [originalJoinedActualReindexDensity944]
  let h:=fun x:I→ℝ=>originalJoinedDensity944 (w.cov A)⁻¹ b x*F x
  change (∫ x:I'→ℝ,h (fun i=>x (e.symm i)))=∫ x:I→ℝ,h x
  have hE(x:I'→ℝ):MeasurableEquiv.piCongrLeft (fun _ : I=>ℝ) e x=(fun i=>x (e.symm i)):=by
    funext i
    obtain ⟨j,rfl⟩:=e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply,e.symm_apply_apply]
  simpa only [hE] using (volume_measurePreserving_piCongrLeft (fun _ : I=>ℝ) e).integral_comp' h

#print axioms originalJoinedQuadraticReindex944
#print axioms originalJoinedPartitionReindex944
#print axioms originalJoinedActualReindexDensity944
#print axioms originalJoinedActualReindexIntegral944
end XuGap.MagneticGrid
