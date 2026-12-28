import XuGap.ActualU2OriginalDenominator
import XuGap.ActualU2SectorVacuum
import XuGap.ActualU2SectorRegions
import Mathlib.MeasureTheory.Measure.WithDensity
namespace XuGap.ActualU2VacuumLaw
noncomputable section
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU2SectorProjection ActualU2SectorRegions ActualU2SectorVacuum
open scoped ENNReal

def originalVacuumDensity (r:ActualU1FiniteRegulator) (U:r.gaugeConfig) : ℝ :=
    ((gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning).re/(actualU1VacuumDenominator r).re

def originalVacuumLaw (r:ActualU1FiniteRegulator) : Measure r.gaugeConfig :=
    (linkMeasure r.geometry.n).withDensity (fun U=>ENNReal.ofReal (originalVacuumDensity r U))

theorem originalVacuumDensity_nonneg (r:ActualU1FiniteRegulator) (U:r.gaugeConfig) :
    0≤originalVacuumDensity r U :=
  div_nonneg (actualU2_original_vacuum_weight_re_nonneg r U) (actualU2_original_denominator_positive r).le

theorem originalVacuumDensity_integrable (r:ActualU1FiniteRegulator) :
    Integrable (originalVacuumDensity r) (linkMeasure r.geometry.n) := by
  unfold originalVacuumDensity
  have h:=Complex.reCLM.integrable_comp (actualU1_vacuum_integrable r)
  exact h.div_const _

theorem originalVacuumDensity_integral_one (r:ActualU1FiniteRegulator) :
    (∫ U,originalVacuumDensity r U ∂linkMeasure r.geometry.n)=1 := by
  unfold originalVacuumDensity
  rw [integral_div]
  have h : (∫ U:r.gaugeConfig, ((gaugeDensity r.beta U:ℂ)*vacuum U masslessTuning).re ∂linkMeasure r.geometry.n)=
      (actualU1VacuumDenominator r).re := by
    unfold actualU1VacuumDenominator FixedRegulator.originalDenominator denominator
    exact Complex.reCLM.integral_comp_comm (actualU1_vacuum_integrable r)
  rw [h,div_self (actualU2_original_denominator_positive r).ne']

theorem originalVacuumLaw_probability (r:ActualU1FiniteRegulator) :
    IsProbabilityMeasure (originalVacuumLaw r) := by
  constructor
  rw [originalVacuumLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (originalVacuumDensity_integrable r) (Filter.Eventually.of_forall (originalVacuumDensity_nonneg r)),
    originalVacuumDensity_integral_one,ENNReal.ofReal_one]

theorem originalVacuumLaw_sector_zero (r:ActualU1FiniteRegulator) :
    originalVacuumLaw r (sectorRegion r.beta 0)ᶜ=0 := by
  rw [originalVacuumLaw,withDensity_apply _ (sectorRegion_open r.beta 0).measurableSet.compl]
  rw [←lintegral_zero (μ:=(linkMeasure r.geometry.n).restrict (sectorRegion r.beta 0)ᶜ)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (sectorRegion_open r.beta 0).measurableSet.compl] with U hU
  have hh : originalVacuumDensity r U=0 := by
    unfold originalVacuumDensity
    by_cases h:gaugeDensity r.beta U=0
    · simp [h]
    · have hz : nativeSector U≠0 := by
        intro he
        exact hU ⟨h,he⟩
      rw [masslessTuning,vacuum_zero_nonzero_sector r.beta U h hz,mul_zero,Complex.zero_re,zero_div]
  rw [hh,ENNReal.ofReal_zero]
#print axioms originalVacuumDensity_nonneg
#print axioms originalVacuumDensity_integrable
#print axioms originalVacuumDensity_integral_one
#print axioms originalVacuumLaw_probability
#print axioms originalVacuumLaw_sector_zero
end
end XuGap.ActualU2VacuumLaw
