import XuGap.WardDefectRows
import XuGap.WardDefectOrder
import XuGap.WardContactBorder
import XuGap.WardGramSoft

/-!
# A power of the physical mass ratio, for each missing direction

Both the determinant envelope and the defect are evaluated on the
same background. A noninvertible vacuum is allowed.
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.WardGram XuGap.WardContact
open XuGap.ActualFilledCenteredNative948
open XuGap.OriginalMeasure (slot_nonzero orderRows)
namespace XuGap.WardDefect

variable {n k : ℕ} [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)
    (f : Fin k → NativeRow n)

attribute [local instance] slot_nonzero

theorem mass_path : kernel U m =
    kernel U 0 + (m:ℂ) • (first n - kernel U 0) := by
  rw [pencil,pencil]
  push_cast
  module

theorem mass_cost (hu : gaugeDensity β U ≠ 0) :
    ‖first n - kernel U 0‖ ≤ 1 := by
  have he : first n * contactFactor U 0 = -(first n - kernel U 0) := by
    rw [contactFactor,mul_neg,mul_add,mul_one,← mul_assoc,first_square,
      neg_mul,one_mul,← sub_eq_add_neg]
  have h := factor_bound β U 0 hu
  rw [← unitary_mul (first n) _ (first_unit n),he,norm_neg,sub_zero,abs_one] at h
  exact h

theorem hard (e : Even n) (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    {t : ℝ} (ht : 0 < t) :
    ‖LatticeGap.berezin U m (centered (List.ofFn f))‖ ≤
      peak (kernel U m) t * (∏ i, Real.sqrt (|1-m| * t⁻¹) * len (f i)) *
        Real.sqrt ((m/t) ^ defect U m f) := by
  have h := clipped_bound (kernel U m) (kernel U 0) (contactFactor U m)
    (Matrix.of (orderRows f)) _ hm (mass_cost β U hu) (mass_path U m)
    ht (factor_bound β U m hu) (centered_border β U m f e hu hm)
  have ho (i : Fin k) : len ((Matrix.of (orderRows f)) i) = len (f i) := len_order (f i)
  simpa only [ho,defect] using h

theorem soft (e : Even n) (hu : gaugeDensity β U ≠ 0) (hm : 0 ≤ m)
    {t : ℝ} (ht : 0 < t) {p : ℕ} (hp : 0 < p) :
    ‖LatticeGap.berezin U m (centered (List.ofFn f))‖ ≤
      pressure (kernel U m) p t * (∏ i, Real.sqrt (|1-m| * t⁻¹) * len (f i)) *
        Real.sqrt ((m/t) ^ defect U m f) := by
  apply (hard β U m f e hu hm ht).trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right (peak_le _ hp ht)
    (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (len_nonneg _))

#print axioms XuGap.WardDefect.mass_path
#print axioms XuGap.WardDefect.mass_cost
#print axioms XuGap.WardDefect.hard
#print axioms XuGap.WardDefect.soft

end XuGap.WardDefect
