import XuGap.MagneticVacuum

/-!
# Magnetic vacuum law

The probability statement is reserved for vacuum observables. A marked
integral must be evaluated on the entire original Haar space.
-/

noncomputable section
open MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n]

theorem magneticVacuum_gauge (β : ℝ) (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    magneticVacuum β (gaugeChange g U) = magneticVacuum β U := by
  rw [magneticVacuum, magneticDensity_gauge, magneticPf_gauge, magneticVacuum]

def normalizedMagnetic (β : ℝ) (U : BoxGauge n) : ℝ :=
  magneticVacuum β U / magneticPartition n β

def magneticLaw (n : ℕ) [NeZero n] (β : ℝ) : Measure (BoxGauge n) :=
  (boxHaar n).withDensity (fun U => ENNReal.ofReal (normalizedMagnetic β U))

theorem normalizedMagnetic_continuous (β : ℝ) :
    Continuous (normalizedMagnetic (n := n) β) :=
  (magneticVacuum_continuous β).div_const _

theorem normalizedMagnetic_nonneg (hn : Even n) (β : ℝ) (U : BoxGauge n) :
    0 ≤ normalizedMagnetic β U :=
  div_nonneg (magneticVacuum_nonneg hn β U) (magneticPartition_pos hn β).le

theorem normalizedMagnetic_integrable (β : ℝ) :
    Integrable (normalizedMagnetic β) (boxHaar n) :=
  (normalizedMagnetic_continuous β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem normalizedMagnetic_integral (hn : Even n) (β : ℝ) :
    (∫ U, normalizedMagnetic β U ∂boxHaar n) = 1 := by
  unfold normalizedMagnetic
  rw [integral_div]
  exact div_self (magneticPartition_pos hn β).ne'

theorem magneticLaw_probability (hn : Even n) (β : ℝ) :
    IsProbabilityMeasure (magneticLaw n β) := by
  rw [isProbabilityMeasure_iff, magneticLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (normalizedMagnetic_integrable β)
      (Filter.Eventually.of_forall (normalizedMagnetic_nonneg hn β)),
    normalizedMagnetic_integral hn, ENNReal.ofReal_one]

theorem magneticLaw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : Even n) (β : ℝ) (f : BoxGauge n → E) :
    (∫ U, f U ∂magneticLaw n β) = ∫ U, normalizedMagnetic β U • f U ∂boxHaar n := by
  rw [magneticLaw, integral_withDensity_eq_integral_toReal_smul
    (normalizedMagnetic_continuous β).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (normalizedMagnetic_nonneg hn β _)]

theorem magneticLaw_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : Even n) (β : ℝ) (g : BoxSite n → GaugeSU) (f : BoxGauge n → E) :
    (∫ U, f (gaugeChange g U) ∂magneticLaw n β) = ∫ U, f U ∂magneticLaw n β := by
  rw [magneticLaw_integral hn, magneticLaw_integral hn,
    ← boxHaar_gauge g (fun U => normalizedMagnetic β U • f U)]
  simp only [normalizedMagnetic, magneticVacuum_gauge]

theorem magneticLaw_regular (hn : Even n) (β : ℝ) :
    ∀ᵐ U ∂magneticLaw n β, U ∈ magneticRegion n β ∧ (magneticOverlap U).det ≠ 0 := by
  apply (ae_withDensity_iff (normalizedMagnetic_continuous β).measurable.ennreal_ofReal).mpr
  refine Filter.Eventually.of_forall ?_
  intro U h
  have hw : magneticVacuum β U ≠ 0 := by
    intro he
    exact h (by simp [normalizedMagnetic,he])
  have hu := magneticRegion_mem (left_ne_zero_of_mul hw)
  exact ⟨hu, mt (magneticPf_zero_iff hn U).mpr (right_ne_zero_of_mul hw)⟩

end XuGap

#print axioms XuGap.magneticVacuum_gauge
#print axioms XuGap.normalizedMagnetic_continuous
#print axioms XuGap.normalizedMagnetic_nonneg
#print axioms XuGap.normalizedMagnetic_integrable
#print axioms XuGap.normalizedMagnetic_integral
#print axioms XuGap.magneticLaw_probability
#print axioms XuGap.magneticLaw_integral
#print axioms XuGap.magneticLaw_gauge
#print axioms XuGap.magneticLaw_regular
