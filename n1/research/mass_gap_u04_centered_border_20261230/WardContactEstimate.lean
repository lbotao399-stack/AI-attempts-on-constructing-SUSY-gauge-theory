import XuGap.WardContactMixed
import XuGap.WardContactPhysical
import XuGap.WardGramSoft

/-!
# The clipped and smooth bounds for the centered determinant
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.WardGram
open XuGap.OriginalMeasure (slot_nonzero orderRows)
namespace XuGap.WardContact

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)
    (f : Fin k → Slot n → ℂ) {t : ℝ}
attribute [local instance] slot_nonzero

theorem modified_cut (ha : gaugeDensity β U ≠ 0) (ht : 0 < t)
    {z : ℂ} (hz : z^2 = (augmented U m f).det) :
    ‖z‖ ≤ peak (kernel U m) t * ∏ i, (Real.sqrt (|1-m| * t⁻¹) * len (f i)) := by
  have hd := clip_unit (kernel U m) ht
  have h := clip_dominates (kernel U m) t
  have hc : ‖contactFactor U m * (clip (kernel U m) t)⁻¹‖ ≤ |1-m| * t⁻¹ :=
    (norm_mul_le _ _).trans
      (mul_le_mul (factor_bound β U m ha) (clip_cost _ ht) (norm_nonneg _) (abs_nonneg _))
  have hh := modified _ _ (Matrix.of (orderRows f)) hd h _ hc hz
  rw [clip_volume _ ht] at hh
  have ho (i : Fin k) : len ((Matrix.of (orderRows f)) i) = len (f i) :=
    len_order (f i)
  simpa only [ho,peak] using hh

theorem modified_soft (ha : gaugeDensity β U ≠ 0) (ht : 0 < t)
    {p : ℕ} (hp : 0 < p) {z : ℂ} (hz : z^2 = (augmented U m f).det) :
    ‖z‖ ≤ pressure (kernel U m) p t *
      ∏ i, (Real.sqrt (|1-m| * t⁻¹) * len (f i)) := by
  exact (modified_cut β U m f ha ht hz).trans
    (mul_le_mul_of_nonneg_right (peak_le _ hp ht)
      (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _)))

#print axioms XuGap.WardContact.modified_cut
#print axioms XuGap.WardContact.modified_soft

end XuGap.WardContact
