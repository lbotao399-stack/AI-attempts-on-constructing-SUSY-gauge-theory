import XuGap.WardGramTransfer
import XuGap.WardGramPressure

/-!
# A low-only comparison for the literal ordered gluino word

The first estimate uses the exact clipped determinant. The second
uses only a polynomial in the original normal matrix and scalar
spectral calculus of one nonnegative real number.
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace XuGap.WardGram

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n)
    (m : ℝ) (f : Fin k → Slot n → ℂ) {t : ℝ}
attribute [local instance] slot_nonzero

theorem cut_word (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (ht : 0 < t) :
    ‖fieldWord U m k f‖ ≤ peak (kernel U m) t *
      ∏ i, (Real.sqrt t⁻¹ * len (f i)) := by
  have h := reference_uniform β U m f _ e ha hm (clip_unit _ ht)
    (clip_dominates _ t) (clip_cost _ ht)
  rw [clip_volume _ ht] at h
  exact h

theorem soft_word (e : Even n) (ha : gaugeDensity β U ≠ 0)
    (hm : 0 ≤ m) (ht : 0 < t) {p : ℕ} (hp : 0 < p) :
    ‖fieldWord U m k f‖ ≤ pressure (kernel U m) p t *
      ∏ i, (Real.sqrt t⁻¹ * len (f i)) := by
  refine (cut_word β U m f e ha hm ht).trans (mul_le_mul_of_nonneg_right
    (peak_le _ hp ht) ?_)
  exact Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _)

#print axioms XuGap.WardGram.cut_word
#print axioms XuGap.WardGram.soft_word

end XuGap.WardGram
