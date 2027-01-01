import SeaSquare.Measured
import SeaSquare.Partition

/-! Full original centered words through zero under a rank condition on the low row span. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaSquare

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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι) (F : Ω → ι → Row r.geometry.n)
variable {t b D P M : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hb : 0 < b) (hD : 0 ≤ D)
variable (cap : ∀ w, massSq r I (F w) ≤ D)
variable (σ : ι → ℝ) (T : ι → ℝ) (src : Receipts r μ U I F σ T t P)
variable (s : ℕ) (G : ∀ w, Selection r (U w) I (F w) (s+2))
def budgetK (s : ℕ) (D b P : ℝ) := factorK s D b * P

variable (meas : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable
  (fun w => observe r U I F s G b s w x) μ)
include ht hu hb hD cap src meas in
theorem closed :
    PathBound t (budgetK s D b P) (1+surcharge s t b) (fun x =>
      (∫ w, observe r U I F s G b s w x ∂μ) / (SeaZero.volume r t:ℂ)) :=
  paid_fixed r μ U I F ht hu hb s G meas
    (centered_paid r μ U I F ht hu hb hD cap σ T src s)

include ht hu hb hD cap src meas in
theorem changed {R : ℝ} (hp : 0 ≤ P) (q : SeaZero.volume r t ≤ R * SeaZero.volume r 0) :
    PathBound t (budgetK s D b P * R) (2+surcharge s t b)
      (SeaFour.observed r μ (observe r U I F s G b s)) :=
  paid_varying r μ U I F ht hu hb s G meas
    (centered_paid r μ U I F ht hu hb hD cap σ T src s)
    (mul_nonneg (factorK_nn s hD hb) hp) q

include ht hu hb hD cap src in
theorem full_rank (w : ∀ᵐ y ∂μ, widthLow I (F y) (U y) b ≤ 5)
    (m : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable
      (fun y => observe r U I F s G b 0 y x) μ) :
    PathBound t (budgetK s D b P) (1+surcharge s t b) (fun x =>
      (∫ y, observe r U I F s G b 0 y x ∂μ) / (SeaZero.volume r t:ℂ)) := by
  have e (x : ℝ) : (fun y => observe r U I F s G b s y x) =ᵐ[μ]
      (fun y => observe r U I F s G b 0 y x) :=
    w.mono (fun y h => congrFun (same r (U y) I (F y) (G y) h) x)
  refine extend_path (closed r μ U I F ht hu hb hD cap σ T src s G
    (fun x h => (m x h).congr (e x).symm)) ?_
  intro x _
  rw [integral_congr_ae (e x)]

#print axioms XuGap.SeaSquare.budgetK
#print axioms XuGap.SeaSquare.closed
#print axioms XuGap.SeaSquare.changed
#print axioms XuGap.SeaSquare.full_rank

end XuGap.SeaSquare
