import SeaChiral.Scale
import SeaChiral.Signed

/-! The two-mass comparison needs only an uncut chiral line after integration. -/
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
variable (U : Ω → r.gaugeConfig) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

variable (t : ℝ) (σ : ℝ) (f : Ω → Row r.geometry.n)
variable {a R M : ℝ} {b : ℂ}

structure Source (b : ℂ) (a R M : ℝ) : Prop where
  chirality : ∀ᵐ w ∂μ, Weyl (dual (f w)) σ
  finite : Integrable (signed r U t σ f) μ
  sum : Residual (b * ((∫ w, signed r U t σ f w ∂μ : ℝ) : ℂ)) (t/a) R M

theorem recover (pt : 0 < t) (top : t ≤ 1) (ha : 0 < a) (hr : t / a ≤ R)
    (hl : 1/2 ≤ ‖b * (SeaZero.volume r t : ℂ)‖) (h : Source r μ U t σ f b a R M) :
    a * (∫ w, cost r U t f w ∂μ) ≤ 2 * M * SeaZero.volume r t := by
  have e := h.sum
  rw [paired_integral r μ U pt top h.chirality] at e
  apply residual_budget ha pt hr _ (normalizer r pt top).le hl e
  exact integral_nonneg (fun w => cost_nonneg r U pt top w)

#print axioms XuGap.SeaChiral.Source
#print axioms XuGap.SeaChiral.recover

end XuGap.SeaChiral
