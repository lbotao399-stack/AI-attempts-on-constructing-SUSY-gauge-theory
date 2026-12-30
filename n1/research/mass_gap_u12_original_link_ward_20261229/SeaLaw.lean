import XuGap.SeaPartition

/-!
# The positive sea probability and the undivided numerator

The joint draw includes the factor p_m. There is one scalar divisor.
Only on the admitted set is the numerator divided by p_m to pass from
the original Haar reading to a conditional reading.
-/

noncomputable section
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped ENNReal
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (β m : ℝ) (e : Even n) (hm : 0 < m)

def weightAt (U : Config n) := density β m U / total n β m

def probability (n : ℕ) [NeZero n] (β m : ℝ) : Measure (Config n) :=
  (linkMeasure n).withDensity (fun U => ENNReal.ofReal (weightAt β m U))

include e

theorem weight_cont : Continuous (weightAt (n := n) β m) :=
  (density_continuous β m e).div_const _

theorem admitted : ∀ᵐ U ∂probability n β m, gaugeDensity β U ≠ 0 := by
  rw [probability,ae_withDensity_iff (weight_cont β m e).measurable.ennreal_ofReal]
  exact Filter.Eventually.of_forall fun U h hz => h (by simp [weightAt,density,hz])

include hm

theorem weight_sign (U : Config n) : 0 ≤ weightAt β m U :=
  div_nonneg (density_sign β m e hm U) (total_pos β m e hm).le

theorem weight_mass : ∫ U, weightAt β m U ∂linkMeasure n = 1 := by
  unfold weightAt
  rw [integral_div]
  exact div_self (total_pos β m e hm).ne'

theorem normalized : IsProbabilityMeasure (probability n β m) := by
  letI := links_probability n
  have h := (weight_cont β m e).integrable_of_hasCompactSupport
    (μ := linkMeasure n) (HasCompactSupport.of_compactSpace _)
  constructor
  rw [probability,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall (weight_sign β m e hm)),
    weight_mass β m e hm,ENNReal.ofReal_one]

theorem marginal (g : Config n → ℂ) :
    (∫ U, g U ∂probability n β m) =
      (∫ U, (gaugeDensity β U:ℂ) * vacuum U m * g U ∂linkMeasure n) /
        denominator (n := n) β m := by
  rw [probability,integral_withDensity_eq_integral_toReal_smul
    (weight_cont β m e).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g,
    ← total_cast β m e,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U
  dsimp only
  rw [ENNReal.toReal_ofReal (weight_sign β m e hm _),Complex.real_smul,weightAt,
    Complex.ofReal_div,density_cast β m e,div_mul_eq_mul_div]

theorem source_average (g F : Config n → ℂ)
    (h : ∀ U, gaugeDensity β U ≠ 0 → F U = vacuum U m * g U) :
    (∫ U, (gaugeDensity β U : ℂ) * F U ∂linkMeasure n) / denominator (n := n) β m =
      ∫ U, g U ∂probability n β m := by
  rw [marginal β m e hm]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U
  by_cases ha : gaugeDensity β U = 0
  · simp [ha]
  · simp only [h U ha,mul_assoc]

theorem conditional_word (k : ℕ) (f : Config n → Fin k → Slot n → ℂ) :
    expectation β m k f =
      ∫ U, fieldWord U m k (f U) / vacuum U m ∂probability n β m := by
  apply source_average β m e hm
  intro U ha
  dsimp only
  rw [mul_div_cancel₀ _ (vacuum_nonzero β U m e ha hm)]

#print axioms XuGap.Measured.Sea.weightAt
#print axioms XuGap.Measured.Sea.probability
#print axioms XuGap.Measured.Sea.weight_cont
#print axioms XuGap.Measured.Sea.admitted
#print axioms XuGap.Measured.Sea.weight_sign
#print axioms XuGap.Measured.Sea.weight_mass
#print axioms XuGap.Measured.Sea.normalized
#print axioms XuGap.Measured.Sea.marginal
#print axioms XuGap.Measured.Sea.source_average
#print axioms XuGap.Measured.Sea.conditional_word

end XuGap.Measured.Sea
