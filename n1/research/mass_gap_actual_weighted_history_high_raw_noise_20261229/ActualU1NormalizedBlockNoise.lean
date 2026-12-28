import XuGap.ActualU1GaugeContinuityU01
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
namespace XuGap.ActualU1NormalizedBlockNoise
noncomputable section
open MeasureTheory ActualFiniteSU2OverlapU01 ActualU1GaugeContinuityU01
open scoped ENNReal Matrix BigOperators
/-- November §7.1 (d_rep=2): s(U)=r(U)^2/2=1-ReTr(U)/2. -/
def blockCost (U:SU2):ℝ:=1-traceReal (fundamental U)/2
def blockNoiseWeight (β κ:ℝ) (U:SU2):ℝ:=Real.exp (-(β*κ)*blockCost U)
def blockNoisePartition (β κ:ℝ):ℝ:=∫ U,blockNoiseWeight β κ U ∂gaugeHaar
def blockNoiseDensity (β κ:ℝ) (U:SU2):ℝ:=
  blockNoiseWeight β κ U/blockNoisePartition β κ
def blockNoiseLaw (β κ:ℝ):Measure SU2:=
  gaugeHaar.withDensity (fun U=>ENNReal.ofReal (blockNoiseDensity β κ U))
/-- Exact match to the normalized Hilbert-Schmidt chord squared in §7.1. -/
theorem block_cost_chord_trace (U:SU2):
    blockCost U=(Matrix.trace (star (1-fundamental U)*(1-fundamental U))).re/4 := by
  rw [ActualU1GaugeAdmissionU01.fundamental_chord_matrix]
  unfold blockCost Matrix.trace
  simp [Fin.sum_univ_two,Matrix.one_apply,Complex.add_re]
  ring
theorem block_cost_nonnegative (U:SU2):0≤blockCost U := by
  unfold blockCost
  linarith [ActualU1GaugeAdmissionU01.fundamental_trace_le U]
theorem block_cost_le_two (U:SU2):blockCost U≤2 := by
  have h0:=XuGap.ActualSU2HaarU01.unitary_entry_norm U.val 0 0
  have h1:=XuGap.ActualSU2HaarU01.unitary_entry_norm U.val 1 1
  change ‖fundamental U 0 0‖≤1 at h0
  change ‖fundamental U 1 1‖≤1 at h1
  have h0':-(1:ℝ)≤(fundamental U 0 0).re:=(abs_le.mp ((Complex.abs_re_le_norm _).trans h0)).1
  have h1':-(1:ℝ)≤(fundamental U 1 1).re:=(abs_le.mp ((Complex.abs_re_le_norm _).trans h1)).1
  unfold blockCost traceReal Matrix.trace
  simp only [Fin.sum_univ_two,Complex.add_re]
  change 1-((fundamental U 0 0).re+(fundamental U 1 1).re)/2≤2
  linarith
theorem block_cost_continuous : Continuous blockCost :=
  continuous_const.sub ((traceReal_continuous.comp fundamental_continuous).div_const _)
theorem block_weight_continuous (β κ:ℝ):Continuous (blockNoiseWeight β κ) :=
  Real.continuous_exp.comp (continuous_const.mul block_cost_continuous)
theorem block_weight_integrable (β κ:ℝ):Integrable (blockNoiseWeight β κ) gaugeHaar:=
  (block_weight_continuous β κ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
theorem block_partition_pos (β κ:ℝ):0<blockNoisePartition β κ := by
  unfold blockNoisePartition blockNoiseWeight
  exact integral_exp_pos (block_weight_integrable β κ)
theorem block_density_positive (β κ:ℝ) (U:SU2):0<blockNoiseDensity β κ U :=
  div_pos (Real.exp_pos _) (block_partition_pos β κ)
theorem block_density_integrable (β κ:ℝ):Integrable (blockNoiseDensity β κ) gaugeHaar:=
  (block_weight_integrable β κ).div_const _
theorem block_density_integral_one (β κ:ℝ):(∫ U,blockNoiseDensity β κ U ∂gaugeHaar)=1 := by
  unfold blockNoiseDensity
  rw [integral_div,←blockNoisePartition,div_self (block_partition_pos β κ).ne']
instance block_noise_probability (β κ:ℝ):IsProbabilityMeasure (blockNoiseLaw β κ) := by
  constructor
  rw [blockNoiseLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (block_density_integrable β κ)
      (Filter.Eventually.of_forall fun U=>(block_density_positive β κ U).le),
    block_density_integral_one,ENNReal.ofReal_one]
/-- Right translation of the actual Haar is invariant; no new measure. -/
theorem haar_map_right (Q:SU2):Measure.map (fun U:SU2=>U*Q) gaugeHaar=gaugeHaar := by
  letI : IsProbabilityMeasure (Measure.map (fun U:SU2=>U*Q) gaugeHaar) :=
    MeasureTheory.isProbabilityMeasure_map (measurable_mul_const Q).aemeasurable
  exact ActualSU2HaarU01.haar_unique _
/-- Exact normalizer for the original conditional predictor Q: weight is evaluated at V*Q⁻¹. -/
def predictorDensity (β κ:ℝ) (Q V:SU2):ℝ:=blockNoiseDensity β κ (V*Q⁻¹)
theorem predictor_density_integral_one (β κ:ℝ) (Q:SU2):
    (∫ V,predictorDensity β κ Q V ∂gaugeHaar)=1 := by
  let F:=fun V:SU2=>V*Q⁻¹
  have hm:Measurable F:=measurable_mul_const _
  have hmap:Measure.map F gaugeHaar=gaugeHaar:=haar_map_right Q⁻¹
  have hi:Integrable (blockNoiseDensity β κ) (Measure.map F gaugeHaar):=by
    rw [hmap]; exact block_density_integrable β κ
  unfold predictorDensity
  change (∫ V,blockNoiseDensity β κ (F V) ∂gaugeHaar)=1
  rw [←integral_map hm.aemeasurable hi.aestronglyMeasurable,hmap]
  exact block_density_integral_one β κ
def predictorLaw (β κ:ℝ) (Q:SU2):Measure SU2 :=
  gaugeHaar.withDensity (fun V=>ENNReal.ofReal (predictorDensity β κ Q V))
theorem predictor_density_continuous (β κ:ℝ) (Q:SU2):Continuous (predictorDensity β κ Q) := by
  unfold predictorDensity blockNoiseDensity
  exact ((block_weight_continuous β κ).comp (continuous_id.mul continuous_const)).div_const _
theorem predictor_density_integrable (β κ:ℝ) (Q:SU2):
    Integrable (predictorDensity β κ Q) gaugeHaar:=
  (predictor_density_continuous β κ Q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
instance predictor_law_probability (β κ:ℝ) (Q:SU2):IsProbabilityMeasure (predictorLaw β κ Q) := by
  constructor
  rw [predictorLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (predictor_density_integrable β κ Q)
      (Filter.Eventually.of_forall fun U=>(block_density_positive β κ (U*Q⁻¹)).le),
    predictor_density_integral_one,ENNReal.ofReal_one]
/-- Translation of the independent raw innovation has exactly the original conditional density. -/
theorem predictor_law_right_translate (β κ:ℝ) (Q:SU2):
    Measure.map (fun Y:SU2=>Y*Q) (blockNoiseLaw β κ)=predictorLaw β κ Q := by
  let F:=fun Y:SU2=>Y*Q
  have hm:Measurable F:=measurable_mul_const _
  have hmap:Measure.map F gaugeHaar=gaugeHaar:=haar_map_right Q
  ext S hS
  rw [Measure.map_apply hm hS,predictorLaw,blockNoiseLaw,withDensity_apply _ (hm hS),withDensity_apply _ hS]
  rw [←lintegral_indicator (hm hS),←lintegral_indicator hS]
  conv_rhs => rw [←hmap,lintegral_map (((predictor_density_continuous β κ Q).measurable.ennreal_ofReal).indicator hS) hm]
  apply lintegral_congr_ae
  filter_upwards [] with Y
  by_cases hY:F Y∈S
  · have hpre:Y∈F ⁻¹' S:=hY
    rw [Set.indicator_of_mem hpre,Set.indicator_of_mem hY]
    simp [F,predictorDensity,mul_assoc]
  · have hpre:Y∉F ⁻¹' S:=hY
    rw [Set.indicator_of_not_mem hpre,Set.indicator_of_not_mem hY]
/-- Conditional coarse noise product at a single raw step, not an independent fitted history. -/
def rawNoiseProduct (β κ:ℝ) (m:ℕ):Measure (Config m):=
  Measure.pi (fun _:Link m=>blockNoiseLaw β κ)
instance raw_noise_product_probability (β κ:ℝ) (m:ℕ):
    IsProbabilityMeasure (rawNoiseProduct β κ m) := by
  unfold rawNoiseProduct
  infer_instance
/-- Actual predictor-oriented update: V_b=Y_b Q_b. The predictor is supplied
by the literal stationary/repair path construction, not defined here. -/
def predictorUpdate {m:ℕ} (Q Y:Config m):Config m:=fun b=>Y b*Q b
theorem predictor_relative_noise {m:ℕ} (Q Y:Config m) (b:Link m):
    predictorUpdate Q Y b*(Q b)⁻¹=Y b:=by simp [predictorUpdate,mul_assoc]
def predictorProduct (β κ:ℝ) {m:ℕ} (Q:Config m):Measure (Config m):=
  Measure.pi (fun b=>predictorLaw β κ (Q b))
theorem predictor_product_exact (β κ:ℝ) {m:ℕ} (Q:Config m):
    Measure.map (predictorUpdate Q) (rawNoiseProduct β κ m)=predictorProduct β κ Q := by
  exact (measurePreserving_pi (fun _:Link m=>blockNoiseLaw β κ)
    (fun b=>predictorLaw β κ (Q b)) (fun b=>⟨measurable_mul_const (Q b),predictor_law_right_translate β κ (Q b)⟩)).map_eq
#print axioms block_cost_chord_trace
#print axioms block_cost_nonnegative
#print axioms block_cost_le_two
#print axioms block_cost_continuous
#print axioms block_weight_continuous
#print axioms block_weight_integrable
#print axioms block_partition_pos
#print axioms block_density_positive
#print axioms block_density_integrable
#print axioms block_density_integral_one
#print axioms block_noise_probability
#print axioms haar_map_right
#print axioms predictor_density_integral_one
#print axioms predictor_density_continuous
#print axioms predictor_density_integrable
#print axioms predictor_law_probability
#print axioms predictor_law_right_translate
#print axioms predictor_product_exact
#print axioms raw_noise_product_probability
#print axioms predictor_relative_noise
end
end XuGap.ActualU1NormalizedBlockNoise
