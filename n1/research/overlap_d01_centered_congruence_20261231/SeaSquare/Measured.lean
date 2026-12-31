import SeaSquare.NoLoss

/-! Same record, fixed vacuum and moving vacuum estimates from exactly the same singleton budget. -/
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
def observe (b : ℝ) (j : ℕ) (w : Ω) := totalK r (U w) I (F w) (G w) b j

variable (meas : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable
  (fun w => observe r U I F s G b s w x) μ)

include ht hu hb meas in
theorem paid_fixed (v : centeredPaid r μ U I F t b (s+2) s M) :
    PathBound t M (1+surcharge s t b) (fun x =>
      (∫ w, observe r U I F s G b s w x ∂μ) / (SeaZero.volume r t:ℂ)) := by
  obtain ⟨A,i,e,w⟩ := v
  exact SeaRoster.fixed μ A (observe r U I F s G b s) i
    (add_nonneg zero_le_one (surcharge_nn s ht.le hb))
    (fun y => inflate (band_total r (U y) I (F y) ht hu hb (G y)) (w y))
    meas (normalizer r ht hu) e

include ht hu hb meas in
theorem paid_varying {R : ℝ} (v : centeredPaid r μ U I F t b (s+2) s M) (m : 0 ≤ M)
    (q : SeaZero.volume r t ≤ R * SeaZero.volume r 0) :
    PathBound t (M*R) (2+surcharge s t b) (SeaFour.observed r μ (observe r U I F s G b s)) := by
  obtain ⟨A,i,e,w⟩ := v
  have z : (∫ w, A w ∂μ) ≤ M*R*SeaZero.volume r 0 := by
    rw [mul_assoc]
    exact e.trans (mul_le_mul_of_nonneg_left q m)
  rw [show 2+surcharge s t b = 1+(1+surcharge s t b) by ring]
  exact SeaRoster.varying r μ ht hu A _ i (add_nonneg zero_le_one (surcharge_nn s ht.le hb))
    (fun y => inflate (band_total r (U y) I (F y) ht hu hb (G y)) (w y)) meas z

#print axioms XuGap.SeaSquare.observe
#print axioms XuGap.SeaSquare.paid_fixed
#print axioms XuGap.SeaSquare.paid_varying

end XuGap.SeaSquare
