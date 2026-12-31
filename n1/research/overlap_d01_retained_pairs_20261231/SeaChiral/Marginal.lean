import SeaChiral.Records

/-! A common probability kernel over the original links preserves both vacuum integrals. -/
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

include law in
theorem pulled_finite (t : ℝ) : Integrable (fun w => density r t (U w)) μ :=
  (law.integrable_comp (integrable_all r t).aestronglyMeasurable).mpr (integrable_all r t)

include law in
theorem pulled_mass (t : ℝ) :
    (∫ w, density r t (U w) ∂μ) = SeaZero.volume r t := by
  have i : Integrable (density r t) (Measure.map U μ) := by
    rw [law.map_eq]
    exact integrable_all r t
  rw [← integral_map law.measurable.aemeasurable i.aestronglyMeasurable,
    law.map_eq,divisor_all]

include law in
theorem pulled_change (t : ℝ) :
    (∫ w, density r t (U w) - density r 0 (U w) ∂μ) =
      SeaZero.volume r t - SeaZero.volume r 0 := by
  rw [integral_sub (pulled_finite r μ U law _) (pulled_finite r μ U law _),
    pulled_mass r μ U law,pulled_mass r μ U law]

#print axioms XuGap.SeaChiral.pulled_finite
#print axioms XuGap.SeaChiral.pulled_mass
#print axioms XuGap.SeaChiral.pulled_change

end XuGap.SeaChiral
