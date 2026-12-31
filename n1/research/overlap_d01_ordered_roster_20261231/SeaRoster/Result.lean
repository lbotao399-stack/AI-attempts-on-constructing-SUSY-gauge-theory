import SeaRoster.Cut
import SeaRoster.Original
import SeaRoster.Rates
import SeaRoster.Vacuum

/-! Public results on the positive sea trajectory. No change of the original probability law. -/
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
variable (σ : ι → ℝ) (T : ι → ℝ) (src : Receipts r μ U I F σ T t P)
variable (s : ℕ) (G : ∀ w, Selection r (U w) I (F w) (s+2))
include ht hu hb hD cap src in
theorem centered_original
    (m : AEStronglyMeasurable (resolvedSum r U I F G t b s) μ) :
    Integrable (resolvedSum r U I F G t b s) μ ∧
      (∫ w, resolvedSum r U I F G t b s w ∂μ) / SeaZero.volume r t ≤
        indexCost s * (D/b)^s * D * P :=
  absolute_original r μ U I F ht hu G
    (centered_paid r μ U I F ht hu hb hD cap σ T src s) m

include ht hu hb hD cap src in
theorem raw_original (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
    (m : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable (fun w => response r U I F G b s w x) μ) :
    PathBound t (markup s D (tariff D b) * (P+D)) (1+3*((s+2:ℕ):ℝ))
      (fun x => (∫ w, response r U I F G b s w x ∂μ) / (SeaZero.volume r t:ℂ)) :=
  in_sea r μ U I F ht hu G m
    (raw_paid r μ U I F ht hu hb hD cap σ T src law s)

include ht hu hb hD cap src in
theorem with_five (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
    (thinAt : ∀ w, thin r (U w) I (F w) (G w) b)
    (m : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable (fun w => response r U I F G b 0 w x) μ) :
    PathBound t (markup s D (tariff D b) * (P+D)) (1+3*((s+2:ℕ):ℝ))
      (fun x => (∫ w, response r U I F G b 0 w x ∂μ) / (SeaZero.volume r t:ℂ)) := by
  have e : response r U I F G b 0 = response r U I F G b s := by
    funext w
    exact (no_loss r (U w) I (F w) (G w) (thinAt w)).symm
  rw [e] at m ⊢
  exact raw_original r μ U I F ht hu hb hD cap σ T src s G law m

#print axioms XuGap.SeaRoster.centered_original
#print axioms XuGap.SeaRoster.raw_original
#print axioms XuGap.SeaRoster.with_five

end XuGap.SeaRoster
