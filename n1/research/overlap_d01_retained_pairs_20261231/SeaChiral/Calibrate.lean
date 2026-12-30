import SeaChiral.Remainder
import SeaChiral.Small

/-! Use the vacuum estimate only at its small positive mass. -/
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

include law h

theorem calibrated {D η K P : ℝ} (hp : 0 < η) (hu : η ≤ 1)
    (hd : 0 ≤ D) (d : D ≤ P) (q : (∑ i ∈ I, M i) ≤ P)
    (hk : 0 ≤ K) (src : Budget r t (K*η^2)) :
    Integrable (adjusted r U I F t a D η) μ ∧
    (∫ w, adjusted r U I F t a D η w ∂μ) / SeaZero.volume r 0 ≤ (2 + 5*K)*P*η := by
  obtain ⟨j,s⟩ := combined_integral r μ U I σ F law h D hp
  exact ⟨j,(div_le_iff₀ (volume_pos r)).mpr (s.trans
    (remainder (volume_pos r) hp hu hk hd (source_nonneg r μ U I σ F h) d q src))⟩

theorem original_scale {D τ K P w : ℝ} (ht : 0 ≤ τ)
    (hd : 0 ≤ D) (d : D ≤ P) (q : (∑ i ∈ I, M i) ≤ P)
    (hk : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) (src : Budget r t (costAt K w τ)) :
    Integrable (adjusted r U I F t a D (Real.exp (-τ))) μ ∧
    (∫ z, adjusted r U I F t a D (Real.exp (-τ)) z ∂μ) / SeaZero.volume r 0 ≤
      (2 + 10*K)*P*Real.exp (-τ) := by
  rw [show 10*K = 5*(2*K) by ring]
  exact calibrated r μ U I σ F law h (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)) hd d q (by positivity : 0 ≤ 2*K)
    (exponential_budget hk hw src)

#print axioms XuGap.SeaChiral.calibrated
#print axioms XuGap.SeaChiral.original_scale

end XuGap.SeaChiral
