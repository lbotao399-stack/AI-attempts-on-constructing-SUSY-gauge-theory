import XuGap.WardTaperBudget
import XuGap.SeaLaw

/-!
# Probability of the original event, with the actual normalization
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] (β : ℝ)
  {a : Slot n → ℝ} {S : Set (Config n)}

def law (β : ℝ) (a : Slot n → ℝ) : Measure (Config n) :=
  (linkMeasure n).withDensity (fun U => ENNReal.ofReal (density β a U / total β a))

theorem law_real (e : Even n) (ha : ∀ i, 0 ≤ a i) (hs : MeasurableSet S) :
    (law β a).real S = probability β a S := by
  have hi : Integrable (fun U => density β a U / total β a) (linkMeasure n) :=
    (density_int β a).div_const _
  have hn (U : Config n) := div_nonneg (density_nn β a U) (total_pos β e ha).le
  rw [measureReal_def,law,withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Filter.Eventually.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn),integral_div]
  rfl

theorem law_prob (e : Even n) (ha : ∀ i, 0 ≤ a i) : IsProbabilityMeasure (law β a) := by
  have hi : Integrable (fun U => density β a U / total β a) (linkMeasure n) :=
    (density_int β a).div_const _
  have hn (U : Config n) := div_nonneg (density_nn β a U) (total_pos β e ha).le
  refine ⟨?_⟩
  rw [law,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn),
    integral_div,← total,div_self (total_pos β e ha).ne',ENNReal.ofReal_one]

theorem sea_law (e : Even n) {m : ℝ} (hm : 0 < m) :
    law β (fun _ : Slot n => m) = XuGap.Measured.Sea.probability n β m := by
  rw [law,constant_total β e hm,funext (constant_density β e hm)]
  rfl

#print axioms XuGap.WardTaper.law
#print axioms XuGap.WardTaper.law_real
#print axioms XuGap.WardTaper.law_prob
#print axioms XuGap.WardTaper.sea_law

end XuGap.WardTaper
