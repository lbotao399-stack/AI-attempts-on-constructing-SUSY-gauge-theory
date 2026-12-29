import XuGap.RetainedWeight

/-!
# Link events with the original normalized measure and every row fixed
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.OriginalMeasure.Occupied.Mass

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (l j : List (Line r.geometry.n))

def eventRead (S : Set r.gaugeConfig) (a : List (Line r.geometry.n)) :=
  ∫ U in S, positiveRead r m l a U ∂linkMeasure r.geometry.n

def eventNorm (W : r.gaugeConfig → Ket r.slots) (U : r.gaugeConfig) :=
  chargeWeight r m U * √(mixed (W U) l j 1)

variable {m} (h : 0 ≤ m) (h' : m ≤ 1)
include h h'

theorem no_slots (U : r.gaugeConfig) :
    positiveRead r m [] [] U = massWeight r m U / normalizer r m := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [positiveRead,chargeWeight,massWeight,ha]
  rw [positiveRead,chargeWeight,massWeight,complete_no_output _ _ _ r.geometry.even ha,
    vacuum_polynomial r.geometry.even ha h h',Complex.ofReal_re,div_mul_eq_mul_div]

theorem normalized : eventRead r m [] Set.univ [] = 1 := by
  rw [eventRead,setIntegral_univ]
  simp only [no_slots r h h']
  rw [integral_div]
  exact div_self (normalizer_positive r h h').ne'

theorem normalized_bound (S : Set r.gaugeConfig) :
    eventRead r m [] S [] ≤ eventRead r m l S [] := by
  apply integral_mono (positive_integrable r m [] [] S) (positive_integrable r m l [] S)
  intro U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [positiveRead,chargeWeight,ha]
  rw [positiveRead,positiveRead,complete_no_output _ _ _ r.geometry.even ha]
  exact mul_le_mul_of_nonneg_left (compulsory_le _ _ _ r.geometry.even ha h)
    (charge_sign r h h' _)

theorem gauge_event (S : Set r.gaugeConfig) (W : r.gaugeConfig → Ket r.slots)
    (hw : ∀ a, Continuous (fun U => (gaugeDensity r.beta U : ℂ) * W U a))
    (b : ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 →
      √(mixed (W U) l j 1) ≤ splitSum j (complete U m (chargeBasis r.geometry.n) l)) :
    IntegrableOn (eventNorm r m l j W) S (linkMeasure r.geometry.n) ∧
    (∫ U in S, eventNorm r m l j W U ∂linkMeasure r.geometry.n) ≤
      splitSum j (eventRead r m l S) := by
  have t : Continuous (eventNorm r m l j W) :=
    reading_continuous _ _ (charge_continuous r m W hw) _ _ _ (charge_sign r h h')
  refine event_bound j (fun U a => positiveRead r m l a U) _
    (fun a => positive_integrable r m l a S) (fun U a => positive_sign r l h h' a U)
    t.aestronglyMeasurable (fun U => mul_nonneg (charge_sign r h h' U) (Real.sqrt_nonneg _)) ?_
  intro U
  by_cases ha : chargeWeight r m U = 0
  · rw [eventNorm,ha,zero_mul]
    exact split_nonneg _ _
  exact (mul_le_mul_of_nonneg_left (b U (charge_support r m U ha))
    (charge_sign r h h' U)).trans_eq (split_scale j _ (charge_sign r h h' U) _).symm

#print axioms XuGap.OriginalMeasure.Occupied.Mass.eventRead
#print axioms XuGap.OriginalMeasure.Occupied.Mass.eventNorm
#print axioms XuGap.OriginalMeasure.Occupied.Mass.no_slots
#print axioms XuGap.OriginalMeasure.Occupied.Mass.normalized
#print axioms XuGap.OriginalMeasure.Occupied.Mass.normalized_bound
#print axioms XuGap.OriginalMeasure.Occupied.Mass.gauge_event

end XuGap.OriginalMeasure.Occupied.Mass
