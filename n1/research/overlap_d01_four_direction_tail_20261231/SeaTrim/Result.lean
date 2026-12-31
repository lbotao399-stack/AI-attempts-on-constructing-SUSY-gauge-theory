import SeaTrim.Vacuum
import SeaTrim.Parameters

/-! Apply the four-direction estimate to the unprojected word and its six-slot specialization. -/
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

variable {S : Set Ω} (mS : MeasurableSet S) (tb : t ≤ b)
variable (outside : ∀ᵐ w ∂μ, w ∉ S → ∃ Q, Cuts (U w) Q 4 ∧
    leak I (rightPart (F w) (1-Q)) (U w) b ≤ t/b*D)
variable (rare : (∫ w in S, effort r U I F t w ∂μ) ≤ (t/b)^s * M * SeaZero.volume r t)

variable (f : Ω → Fin (2*(s+2)) → Row r.geometry.n)
variable (u : ∀ y i, FromFrame I (F y) (f y i))
variable (m : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable
    (fun w => literal r U s f w x) μ)

include ht hu hD u m in
theorem full_word (a : ℝ) (ha : 0 < a) (v : TailBudget r μ U I F s t D M) :
    PathBound t (price s a D * M) (turns (s+2)) (fun x =>
      (∫ y, literal r U s f y x ∂μ) / (SeaZero.volume r t:ℂ)) := by
  let W := fun y => SeaRoster.unchanged r (U y) I (F y) (f y) (u y)
  have e : literal r U s f = observe r U I F s W 1 0 := by
    funext y x
    exact (original r (U y) I (F y) (f y) (u y) 1 x).symm
  rw [e] at m ⊢
  exact fixed_path r μ U I F ht hu hD s W ha 0 m v

include ht hu hD u m cap src mS tb outside rare in
theorem full_exception (p : 0 < s) :
    PathBound t (price s (balance s) D * amountDue D b P M s) (turns (s+2)) (fun x =>
      (∫ y, literal r U s f y x ∂μ) / (SeaZero.volume r t:ℂ)) :=
  full_word r μ U I F ht hu hD s f u m (balance s) (balance_pos s p)
    (exceptional_budget r μ U I F ht hu hD cap σ T src s mS tb outside rare)

include ht hu hD in
theorem six (w : Ω → Fin (2*(1+2)) → Row r.geometry.n)
    (z : ∀ y i, FromFrame I (F y) (w y i))
    (e : ∀ x ∈ Set.Icc 0 t, AEStronglyMeasurable (fun y => literal r U 1 w y x) μ)
    (v : TailBudget r μ U I F 1 t D M) :
    PathBound t (405/4 * D * M) 7 (fun x =>
      (∫ y, literal r U 1 w y x ∂μ) / (SeaZero.volume r t:ℂ)) := by
  rw [← six_amount,← six_turns]
  exact full_word r μ U I F ht hu hD 1 w z e _ (balance_pos _ one_pos) v

#print axioms XuGap.SeaTrim.full_word
#print axioms XuGap.SeaTrim.full_exception
#print axioms XuGap.SeaTrim.six

end XuGap.SeaTrim
