import XuGap.OriginalMarkedComplexMarginal944

/-! Actual full original Gaussian indexed by physical coordinates α.
An actual roster equivalence e partitions those SAME coordinates
into retained and unused lists. Reindexing preserves the original
quadratic and volume, and selected normalized marginal is the
principal covariance compression, not a fitted independent law. -/
namespace XuGap
open Matrix MeasureTheory
open scoped Matrix BigOperators
set_option maxHeartbeats 500000
noncomputable section
variable {α ι κ:Type} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq α] in
theorem originalQuadraticReindex944 {η:Type} [Fintype η] [DecidableEq η]
    (A:Matrix α α ℝ) (e:η≃α) (x:η→ℝ) :
    originalRealQuadratic944 (A.submatrix e e) x =
      originalRealQuadratic944 A (x∘e.symm) := by
  unfold originalRealQuadratic944
  rw [submatrix_mulVec_equiv]
  simp only [dotProduct,Pi.star_apply,Function.comp_apply,star_trivial]
  simpa only [e.symm_apply_apply] using e.sum_comp (fun j=>x (e.symm j)*(A*ᵥ(x∘e.symm)) j)

omit [DecidableEq α] in
theorem originalPartitionReindex944 {η:Type} [Fintype η] [DecidableEq η]
    (A:Matrix α α ℝ) (e:η≃α) (b:ℂ) :
    originalComplexPartition944 (A.submatrix e e) b=originalComplexPartition944 A b := by
  unfold originalComplexPartition944
  simp_rw [originalQuadraticReindex944 A e]
  have P:=volume_measurePreserving_piCongrLeft (fun _ : α=>ℝ) e
  have h:=P.integral_comp' (fun z:α→ℝ=>Complex.exp (-b*(originalRealQuadratic944 A z:ℂ)/2))
  have hE (z:η→ℝ) : (Equiv.piCongrLeft (fun _ : α=>ℝ) e) z=z∘e.symm := by
    funext j
    rw [Equiv.piCongrLeft_apply_eq_cast]
    simp [Function.comp_def]
  simpa only [MeasurableEquiv.coe_piCongrLeft,Function.comp_def,hE] using h


#print axioms originalQuadraticReindex944
#print axioms originalPartitionReindex944
end
end XuGap
