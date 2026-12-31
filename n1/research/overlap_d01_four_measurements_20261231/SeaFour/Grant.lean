import SeaFour.Power

/-! Joint-record power bounds use only first moments of separate measured costs. -/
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
def Grant (t P : ℝ) : Prop :=
  ∃ A : Ω → ℝ, Integrable A μ ∧ (∫ w, A w ∂μ) ≤ P * SeaZero.volume r t ∧
    ∀ w, power r (U w) I (F w) t ≤ A w

include ht hu in
theorem raise_grant (g : Grant r μ U I F t P) (b : P ≤ T) : Grant r μ U I F t T := by
  obtain ⟨A,h,c,s⟩ := g
  exact ⟨A,h,c.trans (mul_le_mul_of_nonneg_right b (normalizer r ht hu).le),s⟩

include law ht hu in
theorem power_grant (h : Integrable (effort r U I F t) μ)
    (q : (∫ w, effort r U I F t w ∂μ) ≤ P * SeaZero.volume r t)
    (m : ∀ w, massSq r I (F w) ≤ M) : Grant r μ U I F t (P + M) := by
  have u := pulled_finite r μ U law t
  refine ⟨fun w => effort r U I F t w + density r t (U w) * M,
    h.add (u.mul_const _),?_,fun w => add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (m w) (density_nn r _ ht hu))⟩
  rw [integral_add h (u.mul_const _),integral_mul_const,pulled_mass r μ U law,add_mul,
    mul_comm (SeaZero.volume r t) M]
  exact add_le_add q le_rfl

include law ht hu in
theorem measured_grant (T : ι → ℝ) (h : ∀ i ∈ I,
    Price r μ U t (fun w => F w i) (a * T i))
    (ha : 0 ≤ a) (q : (∑ i ∈ I, T i) ≤ P)
    (m : ∀ w, massSq r I (F w) ≤ a*P) : Grant r μ U I F t (2*a*P) := by
  obtain ⟨j,c⟩ := effort_price r μ U I F T h ha q (normalizer r ht hu).le
  rw [show 2*a*P = a*P + a*P by ring]
  exact power_grant r μ U I F law ht hu j c m

#print axioms XuGap.SeaFour.Grant
#print axioms XuGap.SeaFour.raise_grant
#print axioms XuGap.SeaFour.power_grant
#print axioms XuGap.SeaFour.measured_grant

end XuGap.SeaFour
