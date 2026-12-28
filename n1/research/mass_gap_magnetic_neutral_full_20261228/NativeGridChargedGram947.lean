import XuGap.NativeGridReferenceGram947
namespace XuGap.NativeGridChargedGram947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
open XuGap.NativeGridCells947 XuGap.NativeGridStep947 XuGap.NativeGridReferenceGram947
open XuGap.MagneticGroundFrameActual947 XuGap.MagneticGroundCover947 XuGap.MagneticCoverDescent947
open XuGap.MagneticPhysicalSeam947 XuGap.MagneticSpin947 XuGap.MagneticLandauNormIdentity947

theorem positive_cube_gram (m n:ℕ) (hm:0 < m) (hn:0 < n) (p q:Fin m × Fin n) :
    (∫ x,⟪positiveGroundCover m n hm hn p x,positiveGroundCover m n hm hn q x⟫_ℂ ∂unitMeasure)=
      if p=q then 1 else 0 := by
  have hp : Continuous (positiveSpinRow m n hm hn p) := by
    have he : positiveSpinRow m n hm hn p=descend (positiveGroundCover m n hm hn p) := by
      funext z
      exact (positiveGroundCover_descend m n hm hn p z).symm
    rw [he]
    apply descend_continuous _ (positiveGroundCover_contDiff_two m n hm hn p).continuous
    · intro x; simpa [phase] using positiveGroundCover_seam m n hm hn p 1 x
    · intro x; simpa [phase] using positiveGroundCover_seam m n hm hn p 3 x
  have hq : Continuous (positiveSpinRow m n hm hn q) := by
    have he : positiveSpinRow m n hm hn q=descend (positiveGroundCover m n hm hn q) := by
      funext z
      exact (positiveGroundCover_descend m n hm hn q z).symm
    rw [he]
    apply descend_continuous _ (positiveGroundCover_contDiff_two m n hm hn q).continuous
    · intro x; simpa [phase] using positiveGroundCover_seam m n hm hn q 1 x
    · intro x; simpa [phase] using positiveGroundCover_seam m n hm hn q 3 x
  simp_rw [positiveGroundCover_tensor]
  change (∫ x,⟪positiveSpinRow m n hm hn p (chart x),positiveSpinRow m n hm hn q (chart x)⟫_ℂ ∂unitMeasure)=_
  rw [chart_inner_integral _ _ hp hq]
  have h := (orthonormal_iff_ite.mp (positiveSpinFrame_orthonormal m n hm hn)) p q
  rw [L2.inner_def] at h
  calc
    _=(∫ z,⟪positiveSpinVector m n hm hn p z,positiveSpinVector m n hm hn q z⟫_ℂ ∂(magMeasure.prod magMeasure)) := by
      apply integral_congr_ae
      filter_upwards [(positiveSpinRow_memLp m n hm hn p).coeFn_toLp,
        (positiveSpinRow_memLp m n hm hn q).coeFn_toLp] with z hp hq
      exact congrArg₂ (fun a b:Spin=>⟪a,b⟫_ℂ) hp.symm hq.symm
    _=_:=h

theorem positive_actual_sample_gram (m n:ℕ) (hm:0 < m) (hn:0 < n) (p q:Fin m × Fin n) :
    ∃ C:ℝ,0≤C ∧ ∀ N:ℕ,0 < N→
      ‖(if p=q then (1:ℂ) else 0)-
        ∑ j:Site N,⟪nativeSample N (positiveGroundCover m n hm hn p) j,
          nativeSample N (positiveGroundCover m n hm hn q) j⟫_ℂ‖≤C/(N:ℝ) := by
  obtain ⟨C,hC,h⟩:=native_smooth_gram_error _ _
    ((positiveGroundCover_contDiff_two m n hm hn p).of_le (by norm_num))
    ((positiveGroundCover_contDiff_two m n hm hn q).of_le (by norm_num))
  refine ⟨C,hC,fun N hN=>?_⟩
  rw [←positive_cube_gram m n hm hn p q]
  exact h N hN

/-- The opposite charge is the actual Majorana-conjugate smooth frame.
No independent Gram estimate or sampled normalization is assumed. -/
theorem negative_cube_gram (m n:ℕ) (hm:0 < m) (hn:0 < n) (p q:Fin m × Fin n) :
    (∫ x,⟪negativeGroundCover m n hm hn p x,negativeGroundCover m n hm hn q x⟫_ℂ ∂unitMeasure)=
      if p=q then 1 else 0 := by
  simp_rw [negativeGroundCover,Function.comp_apply,spinJ_inner]
  simp_rw [←starRingEnd_apply,inner_conj_symm]
  rw [positive_cube_gram]
  by_cases h:p=q <;> simp [h,eq_comm]

theorem negative_actual_sample_gram (m n:ℕ) (hm:0 < m) (hn:0 < n) (p q:Fin m × Fin n) :
    ∃ C:ℝ,0≤C ∧ ∀ N:ℕ,0 < N→
      ‖(if p=q then (1:ℂ) else 0)-
        ∑ j:Site N,⟪nativeSample N (negativeGroundCover m n hm hn p) j,
          nativeSample N (negativeGroundCover m n hm hn q) j⟫_ℂ‖≤C/(N:ℝ) := by
  obtain ⟨C,hC,h⟩:=native_smooth_gram_error _ _
    ((negativeGroundCover_contDiff_two m n hm hn p).of_le (by norm_num))
    ((negativeGroundCover_contDiff_two m n hm hn q).of_le (by norm_num))
  refine ⟨C,hC,fun N hN=>?_⟩
  rw [←negative_cube_gram m n hm hn p q]
  exact h N hN

end
end XuGap.NativeGridChargedGram947
#print axioms XuGap.NativeGridChargedGram947.positive_cube_gram
#print axioms XuGap.NativeGridChargedGram947.positive_actual_sample_gram
#print axioms XuGap.NativeGridChargedGram947.negative_cube_gram
#print axioms XuGap.NativeGridChargedGram947.negative_actual_sample_gram
