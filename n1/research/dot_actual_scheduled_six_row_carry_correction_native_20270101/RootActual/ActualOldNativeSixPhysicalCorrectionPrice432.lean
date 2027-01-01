import OriginalActualSixPhysicalRows851
import ActualOldPhysicalDefectWeightedPrice432

/-! Actual six physical row correction prices from (10.9).  The vector
is the literal clipped/masked carry, not the unmasked coarse field. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
open Matrix
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq C]

theorem actualOldNativeSixMismatchSum432 (D:Rows F B C K):
    (∑ q:C,mismatchEnergy D q)=
      carry D ⬝ᵥ (D.Mᵀ*ᵥ eAll D-D.coarse) := by
  simp [mismatchEnergy,dotProduct,Fintype.sum_prod_type]

theorem actualOldNativeSixDefectSum432 (D:Rows F B C K):
    (∑ q:C,defectEnergy D q)=
      (carry D ⬝ᵥ (defectMatrix D *ᵥ carry D))/2 := by
  simp [defectEnergy,dotProduct,Fintype.sum_prod_type,←Finset.sum_div]

theorem actualOldNativeSixDefectSymm432 (D:Rows F B C K):
    (defectMatrix D)ᵀ=defectMatrix D := by
  simp [defectMatrix,Matrix.transpose_sub,Matrix.transpose_mul]

theorem actualOldNativeSixMismatchPrice432 (D:Rows F B C K)
    (r:CC C→ℝ)(hr:∀q,|(D.Mᵀ*ᵥeAll D-D.coarse) q|≤r q):
    |∑ q:C,mismatchEnergy D q|≤∑ i:CC C,|carry D i| *r i := by
  rw [actualOldNativeSixMismatchSum432]
  unfold dotProduct
  calc
    _ ≤ ∑ i:CC C, |carry D i * (D.Mᵀ*ᵥ eAll D-D.coarse) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)

theorem actualOldNativeSixDefectPrice432 (D:Rows F B C K)
    (g:CC C→ℝ)(hg:∀q,(∑j:CC C,|defectMatrix D q j|)≤g q):
    |∑ q:C,defectEnergy D q|≤(∑i:CC C,(carry D i)^2*g i)/2 := by
  rw [actualOldNativeSixDefectSum432,abs_div,abs_of_nonneg (by norm_num: (0:ℝ)≤2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (actualOldPhysicalDefectWeightedPrice432 (defectMatrix D)
    (actualOldNativeSixDefectSymm432 D) (carry D)).trans
  exact Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hg i) (sq_nonneg _)

theorem actualOldNativeSixCorrectionPrice432 (D:Rows F B C K)
    (g r:CC C→ℝ)(hg:∀q,(∑j:CC C,|defectMatrix D q j|)≤g q)
    (hr:∀q,|(D.Mᵀ*ᵥeAll D-D.coarse) q|≤r q):
    |(∑q:C,mismatchEnergy D q)+(∑q:C,defectEnergy D q)|
      ≤ (∑i:CC C,|carry D i| *r i)+(∑i:CC C,(carry D i)^2*g i)/2 := by
  exact (abs_add_le _ _).trans (add_le_add
    (actualOldNativeSixMismatchPrice432 D r hr) (actualOldNativeSixDefectPrice432 D g hg))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSixCorrectionPrice432
