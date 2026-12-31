import SeaSquare.Closed
import SeaSquare.Norm

/-! An unmasked, single-vacuum path of literal ordered insertions, under the explicit low-rank test. -/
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
variable (f : Ω → Fin (2*(s+2)) → Row r.geometry.n)
variable (u : ∀ y i, FromFrame I (F y) (f y i))

def literal (w : Ω) (m : ℝ) :=
  (gaugeDensity r.beta (U w):ℂ) * fieldWord (U w) m (2*(s+2)) (liftRow (U w) ∘ f w)

include ht hu hb hD cap src u in
theorem original_centered (w : ∀ᵐ y ∂μ, widthLow I (F y) (U y) b ≤ 5)
    (m : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable
      (fun y => literal r U s f y x) μ) :
    PathBound t (budgetK s D b P) (1+surcharge s t b) (fun x =>
      (∫ y, literal r U s f y x ∂μ) / (SeaZero.volume r t:ℂ)) := by
  let S := fun y => SeaRoster.unchanged r (U y) I (F y) (f y) (u y)
  have e : literal r U s f = observe r U I F s S b 0 := by
    funext y x
    exact (original r (U y) I (F y) (f y) (u y) b x).symm
  rw [e] at m ⊢
  exact full_rank r μ U I F ht hu hb hD cap σ T src s S w m

omit [MeasurableSpace Ω] in
include ht hu u in
theorem literal_positive (y : Ω) :
    literal r U s f y t = centeredSigned r (U y) I (F y)
      (SeaRoster.unchanged r (U y) I (F y) (f y) (u y)) t b 0 := by
  rw [← identified r (U y) I (F y) ht hu,original]
  rfl

#print axioms XuGap.SeaSquare.literal
#print axioms XuGap.SeaSquare.original_centered
#print axioms XuGap.SeaSquare.literal_positive

end XuGap.SeaSquare
