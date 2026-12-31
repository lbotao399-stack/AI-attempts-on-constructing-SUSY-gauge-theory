import SeaRoster.Expectation
import SeaRoster.Ledger

/-! One positive denominator on the whole path, or the exact moving denominator with the explicit volume ratio. -/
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
variable (meas : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable
  (fun w => rawTotal r (U w) I (F w) (G w) b s x) μ)
def response (b : ℝ) (s : ℕ) (w : Ω) := rawTotal r (U w) I (F w) (G w) b s

include ht hu meas in
theorem in_sea (v : Paid r μ U I F t b j s M) :
    PathBound t M (1+3*j) (fun x =>
      (∫ w, response r U I F G b s w x ∂μ) / (SeaZero.volume r t:ℂ)) := by
  obtain ⟨A,i,q,w⟩ := v
  exact fixed μ A (response r U I F G b s) i (by positivity : 0 ≤ 1+3*(j:ℝ))
    (fun z => selected r U I F ht hu w z (G z)) meas (normalizer r ht hu) q

include ht hu meas in
theorem moving {R : ℝ} (v : Paid r μ U I F t b j s M) (m : 0 ≤ M)
    (q : SeaZero.volume r t ≤ R * SeaZero.volume r 0) :
    PathBound t (M*R) (2+3*j) (SeaFour.observed r μ (response r U I F G b s)) := by
  obtain ⟨A,i,e,w⟩ := v
  have z : (∫ w, A w ∂μ) ≤ M*R*SeaZero.volume r 0 := by
    rw [mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left q m)
  rw [show 2+3*(j:ℝ) = 1+(1+3*j) by ring]
  exact varying r μ ht hu A _ i (by positivity) (fun y =>
    selected r U I F ht hu w y (G y)) meas z

#print axioms XuGap.SeaRoster.response
#print axioms XuGap.SeaRoster.in_sea
#print axioms XuGap.SeaRoster.moving

end XuGap.SeaRoster
