import SeaChiral.Maximum
import SeaChiral.Narrow

/-! Uniform rapid variation down to zero in the original vacuum units. The integrated signed readings remain explicit inputs. -/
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

theorem retained_rapid {τ : ℕ → ℝ} (growth : Tendsto τ atTop atTop)
    (p j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (r : FixedRegulator) {Ω : Type} [MeasurableSpace Ω]
      (μ : Measure Ω) (U : Ω → r.gaugeConfig) {ι : Type} (I : Finset ι)
      (σ : ι → ℝ) (F : Ω → ι → Row r.geometry.n)
      {t a R : ℝ} {M : ι → ℝ} {b : ℂ} {D P K w : ℝ},
      MeasurePreserving U μ (linkMeasure r.geometry.n) →
      Inputs r μ U I σ F t a R M b →
      0 ≤ D → D ≤ P → (∑ k ∈ I, M k) ≤ P → 0 ≤ K → (2+10*K)*P ≤ τ i ^ p →
      w ≤ Real.exp (-2*τ i) → Budget r t (costAt K w (τ i)) →
      ∃ W : Ω → ℝ, Integrable W μ ∧
        τ i ^ j * ((∫ z, W z ∂μ) / SeaZero.volume r 0) < ε ∧
        ∀ z, 0 ≤ W z ∧ oscillation r U I F t (a*D) z ≤ ENNReal.ofReal (W z) := by
  have l := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (j+p)).comp growth
  filter_upwards [l.eventually (gt_mem_nhds he),growth.eventually (eventually_gt_atTop 0)]
    with i h t0
  intro r Ω _ μ U ι I σ F t a R M b D P K w law inputs hd d q hk e hw src
  obtain ⟨W,g,c,u⟩ := path_maximum r μ U I σ F law inputs (le_of_lt t0) hd d q hk hw src
  refine ⟨W,g,?_,u⟩
  change τ i ^ (j+p) * Real.exp (-τ i) < ε at h
  rw [pow_add,mul_assoc] at h
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (c.trans (mul_le_mul_of_nonneg_right e (Real.exp_pos _).le))
    (pow_nonneg (le_of_lt t0) _)) h

#print axioms XuGap.SeaChiral.retained_rapid

end XuGap.SeaChiral
