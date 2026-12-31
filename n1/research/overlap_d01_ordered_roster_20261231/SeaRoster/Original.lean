import SeaRoster.CenteredReceipt
import SeaRoster.Numerator

/-! Return every selected estimate to the unmodified positive sea divisor. -/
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
variable {j s : ℕ} (G : ∀ w, Selection r (U w) I (F w) j)

def resolvedSum (t b : ℝ) (s : ℕ) (w : Ω) := centeredAbs r (U w) I (F w) (G w) t b s
def coefficient (t b : ℝ) (s : ℕ) (w : Ω) := centeredSigned r (U w) I (F w) (G w) t b s

include ht hu in
theorem absolute_original (v : centeredPaid r μ U I F t b j s M)
    (meas : AEStronglyMeasurable (resolvedSum r U I F G t b s) μ) :
    Integrable (resolvedSum r U I F G t b s) μ ∧
      (∫ w, resolvedSum r U I F G t b s w ∂μ) / SeaZero.volume r t ≤ M := by
  obtain ⟨A,i,e,h⟩ := v
  have m (w : Ω) : resolvedSum r U I F G t b s w ≤ A w :=
    (all_abs r (U w) I (F w) ht hu (G w) b s).trans (h w)
  have z : Integrable (resolvedSum r U I F G t b s) μ := by
    refine i.mono' meas (Eventually.of_forall fun w => ?_)
    rw [resolvedSum,Real.norm_of_nonneg ((norm_nonneg _).trans (signed_abs r (U w) I (F w) ht hu (G w) b s))]
    exact m w
  exact ⟨z,(div_le_iff₀ (normalizer r ht hu)).mpr ((integral_mono z i m).trans e)⟩

include ht hu in
theorem signed_original (v : centeredPaid r μ U I F t b j s M)
    (meas : AEStronglyMeasurable (coefficient r U I F G t b s) μ) :
    ‖(∫ w, coefficient r U I F G t b s w ∂μ) / (SeaZero.volume r t:ℂ)‖ ≤ M := by
  obtain ⟨A,i,e,h⟩ := v
  have m (w : Ω) : ‖coefficient r U I F G t b s w‖ ≤ A w :=
    (signed_abs r (U w) I (F w) ht hu (G w) b s).trans
      ((all_abs r (U w) I (F w) ht hu (G w) b s).trans (h w))
  have z := i.mono' meas (Eventually.of_forall m)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (normalizer r ht hu).le,
    div_le_iff₀ (normalizer r ht hu)]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono z.norm i m).trans e)

#print axioms XuGap.SeaRoster.resolvedSum
#print axioms XuGap.SeaRoster.coefficient
#print axioms XuGap.SeaRoster.absolute_original
#print axioms XuGap.SeaRoster.signed_original

end XuGap.SeaRoster
