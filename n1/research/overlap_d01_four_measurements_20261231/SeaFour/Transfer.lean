import SeaFour.Grant

/-! A retained donor or a smaller residual donor, with no second source moment. -/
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
variable (σ : ι → ℝ) {R : ℝ} {z : ι → ℝ} {b : ℂ}
variable (src : Inputs r μ U I σ F t a R z b)
include law src

theorem retained_grant (q : (∑ i ∈ I, z i) ≤ T)
    (m : ∀ w, massSq r I (F w) ≤ M) :
    Grant r μ U I F t (2*T/a + M) := by
  apply power_grant r μ U I F law src.active src.unit (effort_finite r μ U I σ F src) _ m
  rw [div_mul_eq_mul_div,le_div_iff₀ src.mesh,mul_comm _ a]
  exact (effort_budget r μ U I σ F src).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left q (by norm_num)) (normalizer r src.active src.unit).le)

theorem defect_grant {δ : ℝ} (hp : 0 ≤ P) (he : 0 ≤ δ)
    (q : (∑ i ∈ I, z i) ≤ δ^2 * P)
    (m : ∀ w, massSq r I (F w) ≤ a*P) :
    Grant r μ U I F t (2*(δ+a)^2*P/a) := by
  have ha := src.mesh
  apply raise_grant r μ U I F src.active src.unit
    (retained_grant r μ U I F law σ src q m)
  rw [le_div_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne']
  nlinarith only [mul_nonneg (mul_nonneg he ha.le) hp,mul_nonneg (sq_nonneg a) hp]

theorem ordinary_grant (hp : 0 ≤ P) (ha : a ≤ 1) (q : (∑ i ∈ I, z i) ≤ P)
    (m : ∀ w, massSq r I (F w) ≤ a*P) : Grant r μ U I F t (3*P/a) := by
  have pa := src.mesh
  apply raise_grant r μ U I F src.active src.unit
    (retained_grant r μ U I F law σ src q m)
  rw [le_div_iff₀ pa,add_mul,div_mul_cancel₀ _ pa.ne']
  nlinarith only [mul_le_mul_of_nonneg_right (show a ^ 2 ≤ 1 from pow_le_one₀ pa.le ha) hp]

#print axioms XuGap.SeaFour.retained_grant
#print axioms XuGap.SeaFour.defect_grant
#print axioms XuGap.SeaFour.ordinary_grant

end XuGap.SeaFour
