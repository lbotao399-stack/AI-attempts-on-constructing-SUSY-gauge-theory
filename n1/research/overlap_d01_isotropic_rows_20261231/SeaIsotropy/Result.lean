import SeaIsotropy.Asymptotic
import SeaIsotropy.Majorant
import SeaIsotropy.Coordinate

/-! Uniform rapid convergence with the supremum taken inside the field integral and both masses in the closed half interval. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaIsotropy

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
variable {D : ℝ} (hD : 0 < D) {p b : ℕ} {τ K w : ℕ → ℝ}
    (r : ℕ → FixedRegulator) (period : ∀ᶠ i in atTop, periodOf (r i) = D)
    (growth : Tendsto τ atTop atTop)
    (costs : ∀ᶠ i in atTop, 0 ≤ K i ∧ K i ≤ (τ i)^p ∧ w i ≤ Real.exp (-2*τ i))
    (source : ∀ᶠ i in atTop, probeMass (r i) (τ i) ≤ 1 ∧
      Budget (r i) (probeMass (r i) (τ i)) (costAt (K i) (w i) (τ i)))

include hD period growth costs source

theorem uniform_adaptive (b a : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {ι : Type} (I : Finset ι) (F : ι → Row (r i).geometry.n),
    massSq (r i) I F ≤ ((τ i)^b)^2 →
      ∃ W : (r i).gaugeConfig → ℝ, Integrable W (linkMeasure (r i).geometry.n) ∧
      (τ i)^a * ((∫ U, W U ∂linkMeasure (r i).geometry.n) / SeaZero.volume (r i) 0) < ε ∧
      ∀ U, 0 ≤ W U ∧ worst (r i) I F (probeMass (r i) (τ i) / 2) U ≤ ENNReal.ofReal (W U) := by
  filter_upwards [source,scalar_rapid hD r period growth costs b a he] with i hi h
  intro ι I F hf
  have m := probe_pos (r i) (τ i)
  have k := pow_pos h.1 b
  obtain ⟨e,q,p⟩ := maximum (r i) I F m hi.1 hi.2 k hf
  exact ⟨_,e,lt_of_le_of_lt (mul_le_mul_of_nonneg_left q (pow_nonneg h.1.le a)) h.2,
    fun U => ⟨cover_nn (r i) I F m hi.1 k U,p U⟩⟩

#print axioms XuGap.SeaIsotropy.uniform_adaptive

end XuGap.SeaIsotropy
