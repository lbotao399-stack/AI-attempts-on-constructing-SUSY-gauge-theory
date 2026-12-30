import XuGap.HaarSupport
import XuGap.VacuumSign

/-!
# Positive normalization for the admitted massive sea

This uses the original denominator at the same mass as the numerator.
The even side length fixes the orientation. The coefficient of the
gauge action is arbitrary and unchanged throughout.
-/

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
namespace XuGap.Measured.Sea

variable {n : ℕ} [NeZero n] (β m : ℝ) (e : Even n) (hm : 0 < m)

def density (U : Config n) : ℝ := gaugeDensity β U * (vacuum U m).re

def total (n : ℕ) [NeZero n] (β m : ℝ) : ℝ :=
  ∫ U : Config n, density β m U ∂linkMeasure n

include e

theorem density_cast (U : Config n) :
    (density β m U : ℂ) = (gaugeDensity β U : ℂ) * vacuum U m := by
  by_cases ha : gaugeDensity β U = 0
  · simp [density,ha]
  rw [density,Complex.ofReal_mul,Complex.conj_eq_iff_re.mp (vacuum_real β U m e ha)]

theorem density_continuous : Continuous (density (n := n) β m) := by
  have h : Continuous (fun U : Config n => (density β m U : ℂ)) := by
    simpa only [density_cast β m e,fieldWord_empty] using
      actual_weighted_word_continuous β m 0
        (fun (_:Config n) (j:Fin 0) => Fin.elim0 j) continuous_const
        (fun U h => actual_slack_admitted β U h)
  exact Complex.continuous_re.comp h

theorem total_cast : (total n β m : ℂ) = denominator (n := n) β m := by
  rw [total,← integral_complex_ofReal]
  simp only [denominator,density_cast β m e]

include hm

theorem density_sign (U : Config n) : 0 ≤ density β m U := by
  by_cases ha : gaugeDensity β U = 0
  · simp [density,ha]
  exact mul_nonneg (density_nonneg _ _) (vacuum_positive β U e ha m hm).le

theorem density_strict (U : Config n) (ha : gaugeDensity β U ≠ 0) :
    0 < density β m U :=
  mul_pos (lt_of_le_of_ne (density_nonneg β U) (Ne.symm ha)) (vacuum_positive β U e ha m hm)

theorem total_pos : 0 < total n β m := by
  letI := links_full n
  letI := links_probability n
  exact (density_continuous β m e).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (density_sign β m e hm)
    (density_strict β m e hm 1 (density_at_one n β).ne').ne'

theorem denominator_ne : denominator (n := n) β m ≠ 0 := by
  rw [← total_cast β m e,Complex.ofReal_ne_zero]
  exact (total_pos β m e hm).ne'

theorem empty_massive : expectation (n := n) β m 0 (fun _ j => Fin.elim0 j) = 1 :=
  expectation_empty _ _ (denominator_ne β m e hm)

#print axioms XuGap.Measured.Sea.density
#print axioms XuGap.Measured.Sea.total
#print axioms XuGap.Measured.Sea.density_cast
#print axioms XuGap.Measured.Sea.density_continuous
#print axioms XuGap.Measured.Sea.total_cast
#print axioms XuGap.Measured.Sea.density_sign
#print axioms XuGap.Measured.Sea.density_strict
#print axioms XuGap.Measured.Sea.total_pos
#print axioms XuGap.Measured.Sea.denominator_ne
#print axioms XuGap.Measured.Sea.empty_massive

end XuGap.Measured.Sea
