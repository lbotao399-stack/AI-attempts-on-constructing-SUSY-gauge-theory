import SeaChiral.Band

/-! Uniform summed bounds on low subcollections. Both profile families and all nodes are chosen inside the majorant. -/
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

include h

theorem uniform_window {d : ℝ} (hd : d^2 < 1) :
    ∃ A : Ω → ℝ, Integrable A μ ∧
      (∫ z, A z ∂μ) / SeaZero.volume r t ≤ reach t d / a * (2 * ∑ i ∈ I, M i) ∧
      ∀ z, 0 ≤ A z ∧ ∀ (J : Finset ℝ), J ⊆ spectrumRows (U z) →
      (∀ c ∈ J, c^2 ≤ d^2) →
      ∀ v w : ℝ → ι → ℂ, (∀ c ∈ J, ∑ i ∈ I, ‖v c i‖^2 ≤ 1) →
      (∀ c ∈ J, ∑ i ∈ I, ‖w c i‖^2 ≤ 1) →
      ∀ (N : ℝ → ℕ) (q : ℝ → ℕ → ℝ), (∀ c ∈ J, Monotone (q c)) →
      (∀ c ∈ J, 0 ≤ q c 0) → (∀ c ∈ J, q c (N c) ≤ t) →
      (∑ c ∈ J, ‖value r (synthesis I (F z) (v c)) (synthesis I (F z) (w c)) (U z) (q c 0) c‖) ≤ A z ∧
      (∑ c ∈ J, length (fun m => value r (synthesis I (F z) (v c)) (synthesis I (F z) (w c)) (U z) m c)
        (N c) (q c)) ≤ 2 * A z ∧
      (∑ c ∈ J, length (fun m => (factorAt r m : ℂ) *
        value r (synthesis I (F z) (v c)) (synthesis I (F z) (w c)) (U z) m c) (N c) (q c)) ≤ 3 * A z := by
  obtain ⟨i,u⟩ := band_bound r μ U I σ F h d
  refine ⟨_,i,u,fun z => ⟨mul_nonneg (Real.sqrt_nonneg _)
    (effort_nonneg r μ U I σ F h z),?_⟩⟩
  intro J hj lo v w hv hw N q o l g
  have a0 := band_sum r U I F (d:=d) (C:=1) zero_le_one h.active h.unit z hj
  have a1 := band_sum r U I F (d:=d) (C:=2) (by norm_num) h.active h.unit z hj
  have a2 := band_sum r U I F (d:=d) (C:=3) (by norm_num) h.active h.unit z hj
  simp only [one_mul] at a0
  exact ⟨a0 _ (fun c hc => low_cell r I (F z) (U z) h.active h.unit (hj hc)
    (hv c hc) (hw c hc) hd (lo c hc)
    ⟨l c hc,((o c hc) (Nat.zero_le _)).trans (g c hc)⟩),
    a1 _ (fun c hc => low_path r I (F z) (U z) h.active h.unit (hj hc)
      (hv c hc) (hw c hc) hd (lo c hc) _ _ (o c hc) (l c hc) (g c hc)),
    a2 _ (fun c hc => low_divided r I (F z) (U z) h.active h.unit (hj hc)
      (hv c hc) (hw c hc) hd (lo c hc) _ _ (o c hc) (l c hc) (g c hc))⟩

#print axioms XuGap.SeaChiral.uniform_window

end XuGap.SeaChiral
