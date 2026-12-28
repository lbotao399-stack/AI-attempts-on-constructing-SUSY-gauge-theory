import XuGap.ActualU2FlatInvertibility
import XuGap.ActualU2EndpointBridge
import XuGap.ActualU1FiniteWellDefined
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace XuGap
noncomputable section
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU2GaugeMass ActualU2VacuumSign
open ActualU2ChargeOrientation ActualU2FlatInvertibility ActualU2EndpointBridge

theorem actualU2_flat_vacuum_nonzero (r:ActualU1FiniteRegulator) :
    vacuum (identityConfig r.geometry.n) 0 ≠ 0 :=
  massless_vacuum_nonzero_of_overlap_unit r.geometry r.beta _ (identity_gauge_positive r.beta).ne'
    (flat_overlap_unit r.geometry r.beta)

theorem actualU2_original_denominator_positive (r:ActualU1FiniteRegulator) :
    0<(actualU1VacuumDenominator r).re :=
  original_massless_denominator_positive_of_flat_overlap_unit r.geometry r.beta (flat_overlap_unit r.geometry r.beta)

theorem actualU2_original_denominator_nonzero (r:ActualU1FiniteRegulator) :
    actualU1VacuumDenominator r ≠ 0 := by
  intro h
  have hp := actualU2_original_denominator_positive r
  rw [h,Complex.zero_re] at hp
  exact (lt_irrefl 0 hp)

theorem actualU2_original_vacuum_weight_re_nonneg (r:ActualU1FiniteRegulator) (U:r.gaugeConfig) :
    0≤((gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning).re := by
  rw [Complex.re_ofReal_mul]
  rcases eq_or_ne (gaugeDensity r.beta U) 0 with h|h
  · simp [h]
  · exact mul_nonneg (gauge_density_nonnegative r.beta U) (actual_pointwise_massless_nonnegative r.geometry r.beta U h)

theorem actualU2_original_vacuum_weight_im_zero (r:ActualU1FiniteRegulator) (U:r.gaugeConfig) :
    ((gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning).im=0 := by
  rw [Complex.im_ofReal_mul]
  rcases eq_or_ne (gaugeDensity r.beta U) 0 with h|h
  · simp [h]
  · rw [vacuum_im_zero r.beta U h masslessTuning,mul_zero]

theorem actualU2_original_denominator_real (r:ActualU1FiniteRegulator) :
    (actualU1VacuumDenominator r).im=0 := by
  unfold actualU1VacuumDenominator FixedRegulator.originalDenominator denominator
  change Complex.imCLM (∫ U:r.gaugeConfig, (gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning ∂linkMeasure r.geometry.n)=0
  rw [←Complex.imCLM.integral_comp_comm (actualU1_vacuum_integrable r)]
  have he : (fun U:r.gaugeConfig => Complex.imCLM ((gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning)) = fun _=>0 :=
    funext (actualU2_original_vacuum_weight_im_zero r)
  rw [he,integral_zero]

theorem actualU2_empty_source_normalized (r:ActualU1FiniteRegulator) :
    actualU1SourceFunctional r (actualU1EmptyRequest r)=1 := by
  rw [actualU1SourceFunctional,actualU1_empty_word_original_vacuum,div_self (actualU2_original_denominator_nonzero r)]

#print axioms actualU2_flat_vacuum_nonzero
#print axioms actualU2_original_denominator_positive
#print axioms actualU2_original_denominator_nonzero
#print axioms actualU2_original_vacuum_weight_re_nonneg
#print axioms actualU2_original_vacuum_weight_im_zero
#print axioms actualU2_original_denominator_real
#print axioms actualU2_empty_source_normalized
end
end XuGap
