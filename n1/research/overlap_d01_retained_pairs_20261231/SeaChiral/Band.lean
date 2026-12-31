import SeaChiral.Divided
import SeaChiral.Records

/-! Any subcollection may be selected after seeing the draw. The integrable bound covers them all. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (σ : ι → ℝ) (F : Ω → ι → Row r.geometry.n)
variable {t a R : ℝ} {M : ι → ℝ} {b : ℂ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable (h : Inputs r μ U I σ F t a R M b)

omit [MeasurableSpace Ω] in
theorem band_sum {C d : ℝ} (hc : 0 ≤ C) (ht : 0 < t) (hu : t ≤ 1)
    (w : Ω) {J : Finset ℝ} (hj : J ⊆ spectrumRows (U w)) (v : ℝ → ℝ)
    (bnd : ∀ c ∈ J, v c ≤ C * (reach t d * atHeight r I (F w) (U w) t c)) :
    ∑ c ∈ J, v c ≤ C * (reach t d * effort r U I F t w) := by
  apply le_trans (Finset.sum_le_sum bnd)
  rw [← Finset.mul_sum,← Finset.mul_sum,effort,← atHeight_total r I (F w) (U w) ht hu]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg hj fun c _ _ =>
      atHeight_nn r I (F w) (U w) ht hu c) (Real.sqrt_nonneg _)) hc

include h in
theorem band_bound (d : ℝ) :
    Integrable (fun w => reach t d * effort r U I F t w) μ ∧
    (∫ w, reach t d * effort r U I F t w ∂μ) / SeaZero.volume r t ≤
      reach t d / a * (2 * ∑ i ∈ I, M i) := by
  have u := h.mesh
  have y := normalizer r h.active h.unit
  refine ⟨(effort_finite r μ U I σ F h).const_mul _,?_⟩
  rw [integral_const_mul,div_le_iff₀ y,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ u]
  have p := mul_le_mul_of_nonneg_left (effort_budget r μ U I σ F h)
    (show 0 ≤ reach t d from Real.sqrt_nonneg _)
  linarith only [p]

#print axioms XuGap.SeaChiral.band_sum
#print axioms XuGap.SeaChiral.band_bound

end XuGap.SeaChiral
