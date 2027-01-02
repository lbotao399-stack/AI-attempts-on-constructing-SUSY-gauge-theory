import OrbitPositive
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Probability on the true doubled links at a retained scale -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson MeasureTheory Filter
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open ConnectedCutoff
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra componentOrder
open scoped ComplexOrder

variable {N : Side} (v : OrbitVector N)
    (hv : Integrable v (city N)) (hp : ∀ᵐ u ∂city N, 0 ≤ beamZ N (v u))

def projectedLaw : Measure (Orbit N) :=
  (city N).withDensity (fun u => ENNReal.ofReal (‖beamZ N (v u)‖ / ‖orbitValue v‖))

include hp in
theorem projected_real : orbitValue v = (orbitNorm v : ℂ) := by
  rw [orbitNorm,← integral_complex_ofReal]
  exact integral_congr_ae (hp.mono (fun u hu => Complex.eq_coe_norm_of_nonneg hu))

variable (hz : orbitValue v ≠ 0)
include hv hp hz in
theorem projected_probability : IsProbabilityMeasure (projectedLaw v) := by
  have hi : Integrable (fun u => beamZ N (v u)) (city N) := (contraction N).integrable_comp hv
  have hn : 0 ≤ orbitNorm v := integral_nonneg (fun _ => norm_nonneg _)
  have hn' : ‖orbitValue v‖ = orbitNorm v := by
    rw [projected_real v hp,Complex.norm_real,Real.norm_of_nonneg hn]
  constructor
  rw [projectedLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.norm.div_const ‖orbitValue v‖)
      (ae_of_all _ (fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _))),integral_div]
  change ENNReal.ofReal (orbitNorm v / ‖orbitValue v‖) = 1
  rw [← hn', div_self (norm_ne_zero_iff.mpr hz),ENNReal.ofReal_one]

def projectedGauge : ProbabilityMeasure (GaugeField (N*2)) :=
  letI := projected_probability v hv hp hz
  ⟨(projectedLaw v).map readLinks,Measure.isProbabilityMeasure_map
    (read_links_preserve N).measurable.aemeasurable⟩

def gaugeReading (f : GaugeField (N*2) → ℂ) :=
  (∫ u, f (readLinks u) * beamZ N (v u) ∂city N) / orbitValue v

theorem projectedGauge_integral (f : GaugeField (N*2) → ℂ) (hf : Measurable f) :
    (∫ U, f U ∂(projectedGauge v hv hp hz : Measure (GaugeField (N*2)))) = gaugeReading v f := by
  have hi : Integrable (fun u => beamZ N (v u)) (city N) := (contraction N).integrable_comp hv
  change (∫ U, f U ∂(projectedLaw v).map readLinks) = _
  rw [integral_map (read_links_preserve N).measurable.aemeasurable hf.aestronglyMeasurable,
    projectedLaw,integral_withDensity_eq_integral_toReal_smul₀
      (hi.norm.div_const ‖orbitValue v‖).aemeasurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),gaugeReading,← integral_div]
  have hn : 0 ≤ orbitNorm v := integral_nonneg (fun _ => norm_nonneg _)
  refine integral_congr_ae ?_
  filter_upwards [hp] with u hu
  rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (norm_nonneg _)),Complex.real_smul,
    Complex.ofReal_div,← Complex.eq_coe_norm_of_nonneg hu,projected_real v hp,
    Complex.norm_real,Real.norm_of_nonneg hn,div_mul_eq_mul_div,mul_comm]

end
end Paper.Occupied
