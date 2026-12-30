import XuGap.SeaModal
import XuGap.SeaSupport
import XuGap.SeaMean
import XuGap.SeaObservable

/-!
# The actual row energy at positive mass

Pointwise boundedness at a fixed regulator gives integrability. The
bound on the first moment then uses the actual paid pair. The fixed
regulator integrability bound is not used as a uniform estimate.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured.Sea

theorem len_cont {I : Type} [Fintype I] : Continuous (len (I := I)) :=
  (continuous_finset_sum _ fun i _ => (continuous_apply i).norm.pow 2).sqrt

variable {n : ℕ} [NeZero n] (β : ℝ) (e : Even n) {m : ℝ} (hm : 0 < m) (hb : m ≤ 1)
    (u : Config n → Slot n → ℂ) (hu : Measurable u)
    {A : ℝ} (ha : ∀ᵐ U ∂probability n β m, len (u U) ≤ A)

def evolved (m : ℝ) (U : Config n) := len (u U ᵥ* green U m)

def energy (m : ℝ) (U : Config n) := m * (evolved u m U)^2

include e hm hu

theorem evolved_meas : AEStronglyMeasurable (evolved u m) (probability n β m) := by
  apply AEMeasurable.aestronglyMeasurable
  apply from_support β e m
  exact len_cont.measurable.comp
    (row_meas (hu.comp measurable_subtype_coe) (green_cont β hm).measurable)

include hb ha

theorem energy_int : Integrable (energy u m) (probability n β m) := by
  letI := normalized β m e hm
  have h := (evolved_meas β e hm u hu).pow 2
  apply (integrable_const (m*(A/m)^2)).mono' (h.const_mul m)
  filter_upwards [admitted β m e,ha] with U hU hA
  change ‖m*(evolved u m U)^2‖ ≤ m*(A/m)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hm.le (sq_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ hm.le
  apply pow_le_pow_left₀ (len_nonneg _)
  exact (evolved_le U hU (seaHeights U hU) hm (u U) hb).trans
    (div_le_div_of_nonneg_right hA hm.le)

theorem evolved_mean :
    Integrable (evolved u m) (probability n β m) ∧
    (∫ U, evolved u m U ∂probability n β m) ≤
      √((∫ U, energy u m U ∂probability n β m)/m) := by
  letI := normalized β m e hm
  exact weighted_mean (evolved u m) hm (evolved_meas β e hm u hu)
    (energy_int β e hm hb u hu ha)

omit hu ha in
theorem compulsory_int (l : Config n → Line n) (hl : Measurable (fun U => (l U).row))
    {A : ℝ} (hA : ∀ᵐ U ∂probability n β m, len (l U).row ≤ A) :
    Integrable (fun U => compulsory U (l U) m) (probability n β m) :=
  energy_int β e hm hb (fun U => (l U).row) hl hA

#print axioms XuGap.Measured.Sea.len_cont
#print axioms XuGap.Measured.Sea.evolved
#print axioms XuGap.Measured.Sea.energy
#print axioms XuGap.Measured.Sea.evolved_meas
#print axioms XuGap.Measured.Sea.energy_int
#print axioms XuGap.Measured.Sea.evolved_mean
#print axioms XuGap.Measured.Sea.compulsory_int

end XuGap.Measured.Sea
