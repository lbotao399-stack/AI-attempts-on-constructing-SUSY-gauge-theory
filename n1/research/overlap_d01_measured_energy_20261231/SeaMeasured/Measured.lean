import SeaMeasured.Maximum

/-! Single-history measured rows with a polynomial total price, including mixed stencils and paths. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : Ω → ι → Row r.geometry.n)
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable {t D R H P K η τ a : ℝ}
variable (ht : 0 < t) (hu : t ≤ 1)
variable (T : ι → ℝ) {w : ℝ}
theorem effort_price (h : ∀ i ∈ I,
    Price r μ U t (fun z => F z i) (a * T i)) (ha : 0 ≤ a) (q : (∑ i ∈ I, T i) ≤ P)
    (hv : 0 ≤ SeaZero.volume r t) :
    Integrable (effort r U I F t) μ ∧
    (∫ z, effort r U I F t z ∂μ) ≤ a * P * SeaZero.volume r t := by
  obtain ⟨s,p⟩ := sum_price r μ U I (fun i z => F z i) (fun i => a*T i) h
  rw [← Finset.mul_sum] at p
  exact ⟨s,p.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q ha) hv)⟩

include law ht hu in
theorem measured (h : ∀ i ∈ I, Price r μ U t (fun z => F z i) (a * T i))
    (ha : 0 ≤ a) (q : (∑ i ∈ I, T i) ≤ P) (hd : 0 ≤ D) (d : D ≤ P)
    (hp : 0 < η) (he : η ≤ 1) (k : 0 ≤ K) (src : Budget r t (K*η^2)) :
    ∃ A B : Ω → ℝ, Integrable A μ ∧ Integrable B μ ∧
      (∫ z, A z ∂μ) / SeaZero.volume r t ≤ a*P ∧
      (∫ z, B z ∂μ) / SeaZero.volume r 0 ≤ (2+5*K)*(a*P)*η ∧
      Covers r U I F t (a*D) A B := by
  obtain ⟨i,p⟩ := effort_price r μ U I F T h ha q (normalizer r ht hu).le
  have dp := mul_le_mul_of_nonneg_left d ha
  have pos := mul_nonneg ha (hd.trans d)
  obtain ⟨A,B,ai,bi,u,v,b⟩ := simultaneous r μ U I F law ht hu i p (mul_nonneg ha hd)
    pos hp he k dp (by linarith only [pos]) src
  exact ⟨A,B,ai,bi,u.trans (by linarith only [dp]),v,b⟩

#print axioms XuGap.SeaMeasured.effort_price
#print axioms XuGap.SeaMeasured.measured

end XuGap.SeaMeasured
