import SeaChiral.Line

/-! Read all retained rows on the same record before selecting the projections. -/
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

def effort (t : ℝ) (w : Ω) : ℝ := aggregate r I (F w) t (U w)

structure Inputs (t a R : ℝ) (M : ι → ℝ) (b : ℂ) : Prop where
  active : 0 < t
  unit : t ≤ 1
  mesh : 0 < a
  radius : t / a ≤ R
  lower : 1/2 ≤ ‖b * (SeaZero.volume r t : ℂ)‖
  read : ∀ i ∈ I, Source r μ U t (σ i) (fun w => F w i) b a R (M i)

variable (h : Inputs r μ U I σ F t a R M b)
include h

theorem effort_nonneg (w : Ω) : 0 ≤ effort r U I F t w :=
  Finset.sum_nonneg fun i _ =>
    cost_nonneg r U h.active h.unit (f:=fun v => F v i) w

theorem row_finite (i : ι) (hi : i ∈ I) :
    Integrable (fun w => energy r t (F w i) (U w)) μ :=
  cost_integrable r μ U h.active h.unit (h.read i hi).chirality (h.read i hi).finite

theorem effort_finite : Integrable (effort r U I F t) μ :=
  integrable_finset_sum I (row_finite r μ U I σ F h)

theorem effort_budget :
    a * (∫ w, effort r U I F t w ∂μ) ≤ 2 * (∑ i ∈ I, M i) * SeaZero.volume r t := by
  unfold effort SeaIsotropy.aggregate
  rw [integral_finset_sum I (row_finite r μ U I σ F h),
    Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => recover r μ U t (σ i) (fun w => F w i)
    h.active h.unit h.mesh h.radius h.lower (h.read i hi)

#print axioms XuGap.SeaChiral.effort
#print axioms XuGap.SeaChiral.Inputs
#print axioms XuGap.SeaChiral.effort_nonneg
#print axioms XuGap.SeaChiral.row_finite
#print axioms XuGap.SeaChiral.effort_finite
#print axioms XuGap.SeaChiral.effort_budget

end XuGap.SeaChiral
