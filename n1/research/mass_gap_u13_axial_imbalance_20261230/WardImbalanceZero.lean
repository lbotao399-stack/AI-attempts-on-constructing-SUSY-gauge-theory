import XuGap.WardImbalanceOrigin

/-!
# The zero of the same law is the normalized original reference
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardImbalance

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ)

open scoped ENNReal

theorem zero_total : total r.geometry.n r.beta 0 = partition r := rfl

theorem zero_normalized : IsProbabilityMeasure (law r 0) := by
  letI := links_probability r.geometry.n
  have h := (XuGap.Measured.Sea.weight_cont r.beta 0 r.geometry.even).integrable_of_hasCompactSupport
    (μ := linkMeasure r.geometry.n) (HasCompactSupport.of_compactSpace _)
  have hn (U : r.gaugeConfig) : 0 ≤ weightAt r.beta 0 U :=
    div_nonneg (weight_nonneg r U) (partition_pos r).le
  constructor
  rw [law,probability,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall hn)]
  unfold weightAt
  rw [integral_div]
  change ENNReal.ofReal (partition r / partition r) = 1
  rw [div_self (partition_pos r).ne',ENNReal.ofReal_one]

#print axioms XuGap.WardImbalance.zero_total
#print axioms XuGap.WardImbalance.zero_normalized

end XuGap.WardImbalance
