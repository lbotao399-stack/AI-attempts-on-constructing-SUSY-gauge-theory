import XuGap.WardGramMonotone
import XuGap.WardGramRelative

/-!
# Physical determinant comparison on every admitted field

The word on the left and reference vacuum on the right may have
different masses. This still treats exact and accidental zero
modes of the massless operator.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (m : ℝ) (f : Fin k → Slot n → ℂ) (D : Kernel (slotCount n))
attribute [local instance] slot_nonzero

theorem reference (e : Even n) (ha : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    (hd : IsUnit D) (h : Dominated (kernel U m) D) :
    ‖fieldWord U m k f‖ ≤ Real.sqrt ‖D.det‖ *
      ∏ i, Real.sqrt (len (f i) * len (solve D (orderRows f) i)) := by
  have ht := ref_det _ D (Matrix.of (orderRows f)) hd h
  change ‖(augmented U m f).det‖ ≤ ‖D.det‖ *
    ∏ i, (len (orderRow (f i)) * len ((Matrix.of (orderRows f) * D⁻¹) i)) at ht
  rw [← live_square β U m f e ha hm,norm_pow] at ht
  simp only [Matrix.mul_apply_eq_vecMul,len_order] at ht
  have h0 (i : Fin k) := mul_nonneg (len_nonneg (f i))
    (len_nonneg (solve D (orderRows f) i))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (norm_nonneg _),← Finset.prod_pow]
  simp only [Real.sq_sqrt (h0 _)]
  exact ht

theorem reference_mass (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t) (hmt : m ≤ t) :
    ‖fieldWord U m k f‖ ≤ ‖vacuum U t‖ *
      ∏ i, Real.sqrt (len (f i) * len (solve (kernel U t) (orderRows f) i)) := by
  have h := reference β U m f _ e ha hm (kernel_unit β U t e ha ht)
    (monotone β U ha hm hmt)
  have he : vacuum U t ^ 2 = (kernel U t).det :=
    pfaffian_square _ (slot_even _) (skew_majorana β U t ha)
  rwa [← he,norm_pow,Real.sqrt_sq (norm_nonneg _)] at h

#print axioms XuGap.WardGram.reference
#print axioms XuGap.WardGram.reference_mass

end XuGap.WardGram
