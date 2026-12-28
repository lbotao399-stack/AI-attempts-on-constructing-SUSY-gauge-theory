import XuGap.QuarterIndex

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Continuous signed weights on the entire compact gauge space
-/

open MeasureTheory XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
variable (r : XuGap.ActualU1FiniteRegulator)

def massWeight (m : ℝ) (U : r.gaugeConfig) : ℝ :=
  gaugeDensity r.beta U * (vacuum U m).re

theorem mass_cast (m : ℝ) (U : r.gaugeConfig) :
    (massWeight r m U : ℂ) = (gaugeDensity r.beta U : ℂ) * vacuum U m := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [massWeight,ha]
  rw [massWeight,Complex.ofReal_mul,Complex.conj_eq_iff_re.mp
    (vacuum_real r.beta U _ r.geometry.even ha)]

theorem mass_weight_continuous (m : ℝ) : Continuous (massWeight r m) := by
  have hc : Continuous (fun U : r.gaugeConfig => (massWeight r m U:ℂ)) := by
    simpa only [mass_cast,fieldWord_empty] using
      actual_weighted_word_continuous r.beta m 0
        (fun (_:r.gaugeConfig) (j:Fin 0) => Fin.elim0 j) continuous_const
        (fun U h => actual_slack_admitted r.beta U h)
  exact Complex.continuous_re.comp hc

theorem mass_integrable (m : ℝ) :
    Integrable (massWeight r m) (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact (mass_weight_continuous r m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem mass_denominator (m : ℝ) :
    denominator (n := r.geometry.n) r.beta m =
      ((∫ U, massWeight r m U ∂linkMeasure r.geometry.n : ℝ):ℂ) := by
  rw [← integral_complex_ofReal]
  simp only [denominator,mass_cast]

theorem sign_weight (m : ℝ) (U : r.gaugeConfig) :
    massWeight r (-m) U = if (4:ℤ) ∣ indexValue r U then massWeight r m U
      else -massWeight r m U := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [massWeight,ha]
  rcases quarter_dichotomy r U ha with ⟨h,e⟩|⟨h,e⟩ <;>
    simp [massWeight,h,mass_change_vacuum r U ha,e]

theorem positive_mass_weight (m : ℝ) (hm : 0 < m) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) : 0 < massWeight r m U :=
  mul_pos (lt_of_le_of_ne (density_nonneg _ _) ha.symm)
    (vacuum_positive r.beta U r.geometry.even ha m hm)

theorem nonnegative_mass_weight (m : ℝ) (hm : 0 < m) (U : r.gaugeConfig) :
    0 ≤ massWeight r m U := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [massWeight,ha]
  exact (positive_mass_weight r m hm U ha).le

#print axioms XuGap.OriginalMeasure.mass_cast
#print axioms XuGap.OriginalMeasure.mass_weight_continuous
#print axioms XuGap.OriginalMeasure.mass_integrable
#print axioms XuGap.OriginalMeasure.mass_denominator
#print axioms XuGap.OriginalMeasure.sign_weight
#print axioms XuGap.OriginalMeasure.positive_mass_weight
#print axioms XuGap.OriginalMeasure.nonnegative_mass_weight

end XuGap.OriginalMeasure
