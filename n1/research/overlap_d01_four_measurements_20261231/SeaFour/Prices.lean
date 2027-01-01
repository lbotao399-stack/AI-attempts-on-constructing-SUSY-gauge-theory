import SeaFour.Transfer

/-! Three sources on the same draw with distinct scales. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaFour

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
open SeaChiral
open SeaMeasured
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : Ω → ι → Row r.geometry.n)
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {t a T P M : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include law ht hu in
theorem from_prices (T : ι → ℝ) (h : ∀ i ∈ I,
    Price r μ U t (fun z => F z i) (a*T i)) (ha : 0 < a)
    (q : (∑ i ∈ I, T i) ≤ P)
    (m : ∀ w, massSq r I (F w) ≤ a*P) :
    Grant r μ U I F t (2*a^2*P/a) := by
  rw [show 2*a^2*P/a = 2*a*P by field_simp; ring]
  exact measured_grant r μ U I F law ht hu T h ha.le q m

variable (σ : ι → ℝ) {R : ℝ} {z : ι → ℝ} {b : ℂ}
variable (src : Inputs r μ U I σ F t a R z b)

include law src in
theorem from_retained (hp : 0 ≤ P) (ha : a ≤ 1) (q : (∑ i ∈ I, z i) ≤ P)
    (m : ∀ w, massSq r I (F w) ≤ a*P) : Grant r μ U I F t (3*1^2*P/a) := by
  rw [one_pow,mul_one]
  exact ordinary_grant r μ U I F law σ src hp ha q m

theorem averaged_contact (i : Integrable (effort r U I F t) μ)
    (e : (∫ w, effort r U I F t w ∂μ) ≤ P * SeaZero.volume r t)
    (j : Integrable (fun w => density r t (U w) * massSq r I (F w)) μ)
    (c : (∫ w, density r t (U w) * massSq r I (F w) ∂μ) ≤ M * SeaZero.volume r t) :
    Grant r μ U I F t (P + M) := by
  refine ⟨_,i.add j,?_,fun _ => le_rfl⟩
  simp only [Pi.add_apply]
  rw [integral_add i j,add_mul]
  exact add_le_add e c

#print axioms XuGap.SeaFour.from_prices
#print axioms XuGap.SeaFour.from_retained
#print axioms XuGap.SeaFour.averaged_contact

end XuGap.SeaFour
