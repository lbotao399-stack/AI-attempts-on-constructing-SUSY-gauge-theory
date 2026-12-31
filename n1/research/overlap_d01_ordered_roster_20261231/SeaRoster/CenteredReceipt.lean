import SeaRoster.CenterTab
import SeaRoster.Singleton

/-! At the positive reference mass the centered estimate needs only the signed singletons, even on an auxiliary space. -/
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
def centeredPaid (t b : ℝ) (j s : ℕ) (v : ℝ) : Prop :=
  ∃ A : Ω → ℝ, Integrable A μ ∧ (∫ w, A w ∂μ) ≤ v * SeaZero.volume r t ∧
    ∀ w, centerTab r (U w) I (F w) t b j s ≤ A w

variable (σ : ι → ℝ) (T : ι → ℝ) (h : Receipts r μ U I F σ T t P)

include ht hu hb hD cap h in
theorem centered_paid (s : ℕ) :
    centeredPaid r μ U I F t b (s+2) s (factorK s D b * P) := by
  obtain ⟨i,q⟩ := work_budget r μ U I F ht hu σ T h
  refine ⟨_,i.const_mul (factorK s D b),?_,fun w =>
    center_bound_two r (U w) I (F w) ht hu hb (cap w) s⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left q (factorK_nn s hD hb)

include ht hu hb hD cap h in
theorem raw_paid (law : MeasurePreserving U μ (linkMeasure r.geometry.n)) (s : ℕ) :
    Paid r μ U I F t b (s+2) s (markup s D (tariff D b) * (P+D)) :=
  paid r μ U I F ht hu hb hD cap (with_contacts r μ U I F ht hu cap σ T h law) s

#print axioms XuGap.SeaRoster.centeredPaid
#print axioms XuGap.SeaRoster.centered_paid
#print axioms XuGap.SeaRoster.raw_paid

end XuGap.SeaRoster
