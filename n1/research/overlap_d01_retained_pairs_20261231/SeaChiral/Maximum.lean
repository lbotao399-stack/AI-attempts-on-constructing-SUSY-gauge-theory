import SeaChiral.Calibrate

/-! The mass grids, both rows and either choice of divisor are selected after observing the full history. -/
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

def oscillation (t D : ℝ) (w : Ω) : ENNReal :=
  ⨆ p : Scan I (U w) t D, ENNReal.ofReal
    (max (travel r I (F w) (U w) p) (tunedTravel r I (F w) (U w) p))

include law h

theorem path_maximum {D τ K P w : ℝ} (ht : 0 ≤ τ)
    (hd : 0 ≤ D) (d : D ≤ P) (q : (∑ i ∈ I, M i) ≤ P)
    (hk : 0 ≤ K) (hw : w ≤ Real.exp (-2*τ)) (src : Budget r t (costAt K w τ)) :
    ∃ W : Ω → ℝ, Integrable W μ ∧
      (∫ z, W z ∂μ) / SeaZero.volume r 0 ≤ (2 + 10*K)*P*Real.exp (-τ) ∧
      ∀ z, 0 ≤ W z ∧ oscillation r U I F t (a*D) z ≤ ENNReal.ofReal (W z) := by
  obtain ⟨j,x⟩ := original_scale r μ U I σ F law h ht hd d q hk hw src
  refine ⟨_,j,x,?_⟩
  intro z
  have m := uniform r μ U I σ F h hd (Real.exp_pos (-τ)) z
  exact ⟨m.2.1,iSup_le (fun p => ENNReal.ofReal_le_ofReal
    (max_le (m.2.2 p).2.1 (m.2.2 p).2.2))⟩

#print axioms XuGap.SeaChiral.oscillation
#print axioms XuGap.SeaChiral.path_maximum

end XuGap.SeaChiral
