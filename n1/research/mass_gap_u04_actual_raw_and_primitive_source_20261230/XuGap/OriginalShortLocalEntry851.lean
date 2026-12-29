import XuGap.OriginalShortPairedGramRelative851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
open scoped BigOperators Matrix ComplexOrder
variable {I J K:Type*}[Fintype I][Fintype J][Fintype K]
def originalShortEntryTotal851 (A : Matrix I J ℂ) : ℝ :=
  ∑ i,∑ j,‖A i j‖
theorem originalShortEntryTotal_nonneg851 (A : Matrix I J ℂ) :
    0≤originalShortEntryTotal851 A :=
  Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>norm_nonneg _
theorem originalShortEntryTotal_add851 (A B:Matrix I J ℂ) :
    originalShortEntryTotal851 (A+B)≤originalShortEntryTotal851 A+originalShortEntryTotal851 B:=by
  unfold originalShortEntryTotal851
  simp only [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>norm_add_le _ _
theorem originalShortEntryTotal_adj851 (A:Matrix I J ℂ) :
    originalShortEntryTotal851 Aᴴ=originalShortEntryTotal851 A:=by
  unfold originalShortEntryTotal851
  simp only [Matrix.conjTranspose_apply,Complex.star_def,Complex.norm_conj]
  exact Finset.sum_comm
/-- Sum the actual changed factor once and only the adjoining row/column,
rather than summing all unchanged ambient target entries. -/
theorem originalShortEntryTotal_mulRight851 (A:Matrix I J ℂ)(B:Matrix J K ℂ)(b:ℝ)
    (hB:∀ j,∑ k,‖B j k‖≤b):
    originalShortEntryTotal851 (A*B)≤originalShortEntryTotal851 A*b:=by
  unfold originalShortEntryTotal851
  calc
    _≤∑ i,∑ k,∑ j,‖A i j*B j k‖:=by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun k _=>by
        rw [Matrix.mul_apply]
        exact norm_sum_le _ _
    _=∑ i,∑ j,∑ k,‖A i j‖*‖B j k‖:=by
      simp_rw [norm_mul]
      exact Finset.sum_congr rfl fun i _=>Finset.sum_comm
    _≤∑ i,∑ j,‖A i j‖*b:=by
      exact Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j _=>by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _)
    _=_:=by simp_rw [←Finset.sum_mul]
theorem originalShortEntryTotal_mulLeft851 (A:Matrix I J ℂ)(B:Matrix J K ℂ)(a:ℝ)
    (hA:∀ j,∑ i,‖A i j‖≤a):
    originalShortEntryTotal851 (A*B)≤a*originalShortEntryTotal851 B:=by
  rw [←originalShortEntryTotal_adj851 (A*B), Matrix.conjTranspose_mul]
  have h:=originalShortEntryTotal_mulRight851 Bᴴ Aᴴ a
    (fun j=>by simpa only [Matrix.conjTranspose_apply,Complex.star_def,Complex.norm_conj] using hA j)
  simpa only [originalShortEntryTotal_adj851,mul_comm] using h
#print axioms originalShortEntryTotal_nonneg851
#print axioms originalShortEntryTotal_add851
#print axioms originalShortEntryTotal_adj851
#print axioms originalShortEntryTotal_mulRight851
#print axioms originalShortEntryTotal_mulLeft851
end
end XuGap.NativeSchwartz
