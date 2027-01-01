import SeaTrim.Almost
import SeaTrim.Pointwise

/-! A single joint positive bound under the original history measure. The witnesses can depend on the whole history. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTrim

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
open SeaWidths hiding expansion
open SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
open SeaRoster
open SeaSquare
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι) (F : Ω → ι → Row r.geometry.n)
variable {t b D P M : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b) (hD : 0 ≤ D)
variable (cap : ∀ w, massSq r I (F w) ≤ D)
variable (σ : ι → ℝ) (T : ι → ℝ) (src : Receipts r μ U I F σ T t P)
variable (s : ℕ) (G : ∀ w, Selection r (U w) I (F w) (s+2))
variable {a : ℝ} (ha : 0 < a) (j : ℕ)
variable (meas : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable
    (fun w => observe r U I F s G b j w x) μ)

def TailBudget (s : ℕ) (t D M : ℝ) : Prop :=
  ∃ A : Ω → ℝ, Integrable A μ ∧ (∫ w, A w ∂μ) ≤ M * SeaZero.volume r t ∧
    ∀ᵐ w ∂μ, massSq r I (F w) ≤ D ∧ ∃ H R,
      Split I (F w) H R 4 (U w) ∧
      effort r U I F t w * action r I R (U w) t ^ s ≤ A w

include hD ha in
theorem price_nn : 0 ≤ price s a D :=
  mul_nonneg (mul_nonneg (fee_nn s ha) (matchCount_pos _).le) hD

variable (srcB : TailBudget r μ U I F s t D M)

include ht hu hD ha srcB in
theorem majorized (b : ℝ) :
    ∃ A : Ω → ℝ, Integrable A μ ∧ (∫ w, A w ∂μ) ≤ price s a D * M * SeaZero.volume r t ∧
      ∀ᵐ w ∂μ, PathBound t (A w) (turns (s+2)) (observe r U I F s G b j w) := by
  obtain ⟨A,i,l,h⟩ := srcB
  refine ⟨fun w => price s a D * A w,i.const_mul _,?_,?_⟩
  · rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left l (price_nn hD s ha)
  apply h.mono
  rintro w ⟨cap,H,R,e,u⟩
  exact inflate (paid r (U w) I (F w) ht hu cap H R e s (G w) ha b j)
    (mul_le_mul_of_nonneg_left u (price_nn hD s ha))

#print axioms XuGap.SeaTrim.TailBudget
#print axioms XuGap.SeaTrim.price_nn
#print axioms XuGap.SeaTrim.majorized

end XuGap.SeaTrim
