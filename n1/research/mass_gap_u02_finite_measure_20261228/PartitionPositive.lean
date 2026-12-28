import XuGap.HaarSupport
import XuGap.FreeOverlap

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Positive undivided vacuum denominator on the actual finite stage
-/

open MeasureTheory XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01

variable (r : XuGap.ActualU1FiniteRegulator)

def weight (U : r.gaugeConfig) : ℝ := gaugeDensity r.beta U * (vacuum U masslessTuning).re

theorem weight_cast (U : r.gaugeConfig) :
    (weight r U : ℂ) = (gaugeDensity r.beta U : ℂ) * vacuum U masslessTuning := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [weight,ha]
  rw [weight,Complex.ofReal_mul,Complex.conj_eq_iff_re.mp
    (vacuum_real r.beta U _ r.geometry.even ha)]

theorem weight_continuous : Continuous (weight r) := by
  have hc : Continuous (fun U : r.gaugeConfig => (weight r U:ℂ)) := by
    simpa only [weight_cast,fieldWord_empty] using
      actual_weighted_word_continuous r.beta masslessTuning 0
        (fun (_:r.gaugeConfig) (j:Fin 0) => Fin.elim0 j) continuous_const
        (fun U h => actual_slack_admitted r.beta U h)
  exact Complex.continuous_re.comp hc

theorem weight_nonneg (U : r.gaugeConfig) : 0 ≤ weight r U := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [weight,ha]
  exact mul_nonneg (density_nonneg _ _) (vacuum_nonnegative r.beta U r.geometry.even ha _ le_rfl)

theorem flat_weight : 0 < weight r 1 := by
  have d := density_at_one r.geometry.n r.beta
  exact mul_pos d (free_massless_positive r.beta r.geometry.even d.ne')

def partition : ℝ := ∫ U, weight r U ∂linkMeasure r.geometry.n

theorem partition_pos : 0 < partition r := by
  letI := links_full r.geometry.n
  letI := links_probability r.geometry.n
  exact (weight_continuous r).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (weight_nonneg r) (flat_weight r).ne'

theorem actual_partition : XuGap.actualU1VacuumDenominator r = (partition r:ℂ) := by
  rw [partition,← integral_complex_ofReal]
  simp only [XuGap.actualU1VacuumDenominator,FixedRegulator.originalDenominator,denominator,
    weight_cast]

theorem actual_partition_pos : 0 < (XuGap.actualU1VacuumDenominator r).re := by
  rw [actual_partition,Complex.ofReal_re]
  exact partition_pos r

theorem actual_partition_ne_zero : XuGap.actualU1VacuumDenominator r ≠ 0 := by
  rw [actual_partition,Complex.ofReal_ne_zero]
  exact (partition_pos r).ne'

def emptyRequest : XuGap.ActualU1FiniteSourceRequest r :=
  ⟨0,fun _ j => Fin.elim0 j⟩

theorem actual_normalized : XuGap.actualU1SourceFunctional r (emptyRequest r) = 1 :=
  expectation_empty r.beta masslessTuning (actual_partition_ne_zero r)

#print axioms XuGap.OriginalMeasure.weight_cast
#print axioms XuGap.OriginalMeasure.weight_continuous
#print axioms XuGap.OriginalMeasure.weight_nonneg
#print axioms XuGap.OriginalMeasure.flat_weight
#print axioms XuGap.OriginalMeasure.partition_pos
#print axioms XuGap.OriginalMeasure.actual_partition
#print axioms XuGap.OriginalMeasure.actual_partition_pos
#print axioms XuGap.OriginalMeasure.actual_partition_ne_zero
#print axioms XuGap.OriginalMeasure.actual_normalized

end XuGap.OriginalMeasure
