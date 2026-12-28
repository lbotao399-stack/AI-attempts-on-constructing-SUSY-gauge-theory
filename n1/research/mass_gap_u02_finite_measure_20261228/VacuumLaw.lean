import XuGap.PartitionPositive

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# The probability marginal and the undivided finite source functional

Only vacuum-weighted gauge observables are integrated against the marginal.
All source insertions keep the original Haar integral and one global divisor.
-/

open MeasureTheory
open scoped ENNReal

variable (r : XuGap.ActualU1FiniteRegulator)

def normalizedWeight (U : r.gaugeConfig) : ℝ := weight r U / partition r

theorem normalized_continuous : Continuous (normalizedWeight r) :=
  (weight_continuous r).div_const _

theorem normalized_nonneg (U : r.gaugeConfig) : 0 ≤ normalizedWeight r U :=
  div_nonneg (weight_nonneg r U) (partition_pos r).le

theorem normalized_integral :
    ∫ U, normalizedWeight r U ∂linkMeasure r.geometry.n = 1 := by
  unfold normalizedWeight
  rw [integral_div]
  exact div_self (partition_pos r).ne'

def law : Measure r.gaugeConfig := (linkMeasure r.geometry.n).withDensity
  (fun U => ENNReal.ofReal (normalizedWeight r U))

theorem vacuum_probability : IsProbabilityMeasure (law r) := by
  letI := links_probability r.geometry.n
  have h := (normalized_continuous r).integrable_of_hasCompactSupport
    (μ := linkMeasure r.geometry.n) (HasCompactSupport.of_compactSpace _)
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall (normalized_nonneg r)),
    normalized_integral,ENNReal.ofReal_one]

theorem vacuum_marginal (g : r.gaugeConfig → ℂ) :
    (∫ U, g U ∂law r) =
      (∫ U, (gaugeDensity r.beta U:ℂ) * vacuum U masslessTuning * g U
        ∂linkMeasure r.geometry.n) / XuGap.actualU1VacuumDenominator r := by
  rw [law,integral_withDensity_eq_integral_toReal_smul
    (normalized_continuous r).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g,
    actual_partition,← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall ?_)
  intro U
  dsimp only
  rw [ENNReal.toReal_ofReal (normalized_nonneg r _),Complex.real_smul,normalizedWeight,
    Complex.ofReal_div,weight_cast,div_mul_eq_mul_div]

def sourceDensity (q : XuGap.ActualU1FiniteSourceRequest r) (U : r.gaugeConfig) : ℂ :=
  ((gaugeDensity r.beta U:ℂ) * fieldWord U masslessTuning q.degree (q.rows U)) /
    XuGap.actualU1VacuumDenominator r

theorem source_integral (q : XuGap.ActualU1FiniteSourceRequest r) :
    XuGap.actualU1SourceFunctional r q =
      ∫ U, sourceDensity r q U ∂linkMeasure r.geometry.n := by
  unfold sourceDensity
  rw [integral_div]
  rfl

theorem empty_density (U : r.gaugeConfig) :
    sourceDensity r (emptyRequest r) U = (normalizedWeight r U:ℂ) := by
  simp only [sourceDensity,emptyRequest,fieldWord_empty,normalizedWeight,Complex.ofReal_div,
    actual_partition,weight_cast]

theorem weighted_source_integral (q : XuGap.ActualU1FiniteSourceRequest r)
    (hq : Continuous q.rows) :
    Integrable (sourceDensity r q) (linkMeasure r.geometry.n) :=
  (XuGap.actualU1_numerator_integrable r q hq).div_const _

#print axioms XuGap.OriginalMeasure.normalized_continuous
#print axioms XuGap.OriginalMeasure.normalized_nonneg
#print axioms XuGap.OriginalMeasure.normalized_integral
#print axioms XuGap.OriginalMeasure.vacuum_probability
#print axioms XuGap.OriginalMeasure.vacuum_marginal
#print axioms XuGap.OriginalMeasure.source_integral
#print axioms XuGap.OriginalMeasure.empty_density
#print axioms XuGap.OriginalMeasure.weighted_source_integral

end XuGap.OriginalMeasure
