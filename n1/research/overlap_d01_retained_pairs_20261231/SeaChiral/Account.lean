import SeaChiral.Marginal
import SeaChiral.Envelope

/-! Integrating the common pointwise bound on a general space of histories. -/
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

variable (h : Inputs r μ U I σ F t a R M b)
include h

theorem account (d : Ω → ℝ) (hd : Integrable d μ) (D : ℝ) {k : ℝ} (hk : 0 < k) :
    Integrable (fun w => splitBound (d w) (effort r U I F t w) D k) μ ∧
    (∫ w, splitBound (d w) (effort r U I F t w) D k ∂μ) ≤
      splitBound (∫ w, d w ∂μ) (2 * (∑ i ∈ I, M i) * SeaZero.volume r t / a) D k := by
  have j := (hd.mul_const D).const_mul (1/(2*k))
  have l := (effort_finite r μ U I σ F h).const_mul (k/2)
  refine ⟨j.add l,?_⟩
  unfold splitBound
  rw [integral_add j l,integral_const_mul,integral_mul_const,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ h.mesh).mpr (by rw [mul_comm]; exact effort_budget r μ U I σ F h)) (by positivity))

theorem paid (d : Ω → ℝ) (hd : Integrable d μ) {D η : ℝ} (hp : 0 < η) :
    Integrable (fun w => splitBound (d w) (effort r U I F t w) (a*D) (a*η)) μ ∧
    (∫ w, splitBound (d w) (effort r U I F t w) (a*D) (a*η) ∂μ) ≤
        D/(2*η) * (∫ w, d w ∂μ) + η * (∑ i ∈ I, M i) * SeaZero.volume r t := by
  have q := h.mesh
  obtain ⟨j,l⟩ := account r μ U I σ F h d hd (a*D) (mul_pos q hp)
  exact ⟨j,l.trans (le_of_eq (by unfold splitBound;field_simp;ring))⟩

#print axioms XuGap.SeaChiral.account
#print axioms XuGap.SeaChiral.paid

end XuGap.SeaChiral
