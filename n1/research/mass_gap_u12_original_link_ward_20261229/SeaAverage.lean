import XuGap.SeaReadout
import XuGap.SeaEnergy
import XuGap.SeaTotal

/-!
# Integrated absolute variation on all heights

The cost is paid by the same probability as the line. No selection
of a measurable eigenbasis enters the integral. The theorem applies
to measurable rows chosen on the same draw.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (β : ℝ) {m : ℝ} (e : Even n) (hm : 0 < m) (hb : m ≤ 1)
    (u v : Config n → Slot n → ℂ) (hu : Measurable u) (hv : Measurable v)
    {A B : ℝ} (hA : ∀ᵐ U ∂probability n β m, len (u U) ≤ A)
    (hB : ∀ᵐ U ∂probability n β m, len (v U) ≤ B) (h0 : 0 ≤ B)

def variation (m : ℝ) : Config n → ℝ :=
  onSupport (fun z : supportSet n β => ∑ x ∈ (supportGrid β z).points,
    ‖entry z.val (supportGrid β z) (u z.val) (v z.val) (green z.val m) x‖)

include hm hu hv

theorem variation_meas : Measurable (variation β u v m) := by
  apply support_meas
  exact observe_sum (supportGrid β) (square_cont β).measurable
    (green_cont β hm).measurable (hu.comp measurable_subtype_coe)
    (dual_meas (hv.comp measurable_subtype_coe))
    (fun _ _ z => ‖z‖) (fun _ _ _ hr => hr.norm) (fun _ _ => norm_zero)

include e hb hA hB h0

theorem variation_mean :
    Integrable (variation β u v m) (probability n β m) ∧
    (∫ U, variation β u v m U ∂probability n β m) ≤
      B * √((∫ U, energy u m U ∂probability n β m)/m) := by
  letI := normalized β m e hm
  refine propagated_mean (evolved u m) hm (evolved_meas β e hm u hu)
    (energy_int β e hm hb u hu hA) (variation β u v m)
    (variation_meas β hm u v hu hv).aestronglyMeasurable h0 ?_
  filter_upwards [admitted β m e,hB] with U hU hV
  rw [variation,support_value _ _ hU,Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact (green_total U hU (supportGrid β ⟨U,hU⟩) (u U) (v U) hm).trans
    (mul_le_mul_of_nonneg_left hV (len_nonneg _))

omit hu hA in
theorem paired_variation (l : Config n → Line n) (hl : Measurable (fun U => (l U).row))
    {A : ℝ} (hlA : ∀ᵐ U ∂probability n β m, len (l U).row ≤ A) :
    Integrable (variation β (fun U => (l U).row) v m) (probability n β m) ∧
    (∫ U, variation β (fun U => (l U).row) v m U ∂probability n β m) ≤
      B * √((∫ U, compulsory U (l U) m ∂probability n β m)/m) :=
  variation_mean β e hm hb (fun U => (l U).row) v hl hv hlA hB h0

#print axioms XuGap.Measured.Sea.variation
#print axioms XuGap.Measured.Sea.variation_meas
#print axioms XuGap.Measured.Sea.variation_mean
#print axioms XuGap.Measured.Sea.paired_variation

end XuGap.Measured.Sea
