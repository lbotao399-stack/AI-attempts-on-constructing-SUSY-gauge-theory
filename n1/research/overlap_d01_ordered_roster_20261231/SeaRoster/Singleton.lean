import SeaRoster.Ledger

/-! One signed chiral pair on the original history supplies each measured energy. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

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
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι) (F : Ω → ι → Row r.geometry.n)
variable {t b D P M : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b) (hD : 0 ≤ D)
variable (cap : ∀ w, massSq r I (F w) ≤ D)
variable (σ : ι → ℝ) (T : ι → ℝ)

structure Receipts (t P : ℝ) : Prop where
  same : ∀ i ∈ I, ∀ᵐ w ∂μ, Weyl (SeaRows.dual (F w i)) (σ i)
  finite : ∀ i ∈ I, Integrable (SeaChiral.signed r U t (σ i) (fun w => F w i)) μ
  bound : ∀ i ∈ I, (∫ w, SeaChiral.signed r U t (σ i) (fun z => F z i) w ∂μ)
    ≤ t * (T i * SeaZero.volume r t)
  total : ∑ i ∈ I, T i ≤ P

variable (h : Receipts r μ U I F σ T t P)

include ht hu h in
theorem singleton_price (i : ι) (hi : i ∈ I) :
    Price r μ U t (fun w => F w i) (T i) := by
  have z := h.bound i hi
  rw [paired_integral r μ U ht hu (h.same i hi)] at z
  exact ⟨cost_integrable r μ U ht hu (h.same i hi) (h.finite i hi),
    le_of_mul_le_mul_left z ht⟩

include ht hu h in
theorem work_budget :
    Integrable (effort r U I F t) μ ∧ (∫ w, effort r U I F t w ∂μ) ≤ P * SeaZero.volume r t := by
  obtain ⟨u,z⟩ := SeaMeasured.sum_price r μ U I (fun i w => F w i) T
    (singleton_price r μ U I F ht hu σ T h)
  exact ⟨u,z.trans (mul_le_mul_of_nonneg_right h.total (normalizer r ht hu).le)⟩

include ht hu h cap in
theorem with_contacts (law : MeasurePreserving U μ (linkMeasure r.geometry.n)) :
    Grant r μ U I F t (P+D) := by
  obtain ⟨i,y⟩ := work_budget r μ U I F ht hu σ T h
  exact power_grant r μ U I F law ht hu i y cap

#print axioms XuGap.SeaRoster.Receipts
#print axioms XuGap.SeaRoster.singleton_price
#print axioms XuGap.SeaRoster.work_budget
#print axioms XuGap.SeaRoster.with_contacts

end XuGap.SeaRoster
