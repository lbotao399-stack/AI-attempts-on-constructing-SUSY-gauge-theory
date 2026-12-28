import XuGap.VacuumPartition
import XuGap.GaugeMajorana

/-!
# Probability law for gauge observables in the presence of the gluino

The a.e. statement is only for this probability law. A coefficient
with insertions is integrated against the original Haar law.
-/

noncomputable section
open MeasureTheory
namespace XuGap

variable {n : ℕ} [NeZero n]

theorem majoranaPf_gauge (g : BoxSite n → GaugeSU) (U : BoxGauge n) (m : ℝ) :
    majoranaPf (gaugeChange g U) m = majoranaPf U m := by
  have h := congrArg orientedPf (majoranaMatrix_gauge g U m)
  rw [orientedPf_congruence, fullGauge_det, mul_one] at h
  exact h

theorem vacuumDensity_gauge (β : ℝ) (g : BoxSite n → GaugeSU) (U : BoxGauge n) :
    vacuumDensity β (gaugeChange g U) = vacuumDensity β U := by
  rw [vacuumDensity, gaugeDensity_gauge, majoranaPf_gauge, vacuumDensity]

def normalizedVacuum (β : ℝ) (U : BoxGauge n) : ℝ :=
  vacuumDensity β U / majoranaPartition n β

def vacuumLaw (n : ℕ) [NeZero n] (β : ℝ) : Measure (BoxGauge n) :=
  (boxHaar n).withDensity (fun U => ENNReal.ofReal (normalizedVacuum β U))

theorem normalizedVacuum_continuous (β : ℝ) :
    Continuous (normalizedVacuum (n := n) β) :=
  (vacuumDensity_continuous β).div_const _

theorem normalizedVacuum_nonneg (hn : Even n) (β : ℝ) (U : BoxGauge n) :
    0 ≤ normalizedVacuum β U :=
  div_nonneg (vacuumDensity_nonneg hn β U) (majoranaPartition_pos hn β).le

theorem normalizedVacuum_integrable (β : ℝ) :
    Integrable (normalizedVacuum β) (boxHaar n) :=
  (normalizedVacuum_continuous β).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem normalizedVacuum_integral (hn : Even n) (β : ℝ) :
    (∫ U, normalizedVacuum β U ∂boxHaar n) = 1 := by
  unfold normalizedVacuum
  rw [integral_div]
  exact div_self (majoranaPartition_pos hn β).ne'

theorem vacuumLaw_probability (hn : Even n) (β : ℝ) :
    IsProbabilityMeasure (vacuumLaw n β) := by
  rw [isProbabilityMeasure_iff, vacuumLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (normalizedVacuum_integrable β)
      (Filter.Eventually.of_forall (normalizedVacuum_nonneg hn β)),
    normalizedVacuum_integral hn, ENNReal.ofReal_one]

theorem vacuumLaw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : Even n) (β : ℝ) (f : BoxGauge n → E) :
    (∫ U, f U ∂vacuumLaw n β) = ∫ U, normalizedVacuum β U • f U ∂boxHaar n := by
  rw [vacuumLaw, integral_withDensity_eq_integral_toReal_smul
    (normalizedVacuum_continuous β).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (normalizedVacuum_nonneg hn β _)]

theorem vacuumLaw_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hn : Even n) (β : ℝ) (g : BoxSite n → GaugeSU) (f : BoxGauge n → E) :
    (∫ U, f (gaugeChange g U) ∂vacuumLaw n β) = ∫ U, f U ∂vacuumLaw n β := by
  rw [vacuumLaw_integral hn, vacuumLaw_integral hn,
    ← boxHaar_gauge g (fun U => normalizedVacuum β U • f U)]
  simp only [normalizedVacuum, vacuumDensity_gauge]

theorem vacuumLaw_regular (hn : Even n) (β : ℝ) :
    ∀ᵐ U ∂vacuumLaw n β, U ∈ gaugeRegion n β ∧ (physicalOverlap U).det ≠ 0 := by
  apply (ae_withDensity_iff (normalizedVacuum_continuous β).measurable.ennreal_ofReal).mpr
  refine Filter.Eventually.of_forall ?_
  intro U h
  have hw : vacuumDensity β U ≠ 0 := by
    intro he
    exact h (by simp [normalizedVacuum,he])
  have hu := gaugeRegion_mem (left_ne_zero_of_mul hw)
  exact ⟨hu, mt (majoranaPf_zero_iff hn hu).mpr (right_ne_zero_of_mul hw)⟩

end XuGap

#print axioms XuGap.majoranaPf_gauge
#print axioms XuGap.vacuumDensity_gauge
#print axioms XuGap.normalizedVacuum_continuous
#print axioms XuGap.normalizedVacuum_nonneg
#print axioms XuGap.normalizedVacuum_integrable
#print axioms XuGap.normalizedVacuum_integral
#print axioms XuGap.vacuumLaw_probability
#print axioms XuGap.vacuumLaw_integral
#print axioms XuGap.vacuumLaw_gauge
#print axioms XuGap.vacuumLaw_regular
