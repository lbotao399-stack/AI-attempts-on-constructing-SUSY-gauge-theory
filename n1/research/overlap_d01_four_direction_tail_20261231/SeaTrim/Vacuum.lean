import SeaTrim.Event

/-! A stronger sufficient input uses only the original marginal on the exceptional set. -/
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

omit [MeasurableSpace Ω] in
include ht hu cap in
theorem point_energy (w : Ω) :
    effort r U I F t w ≤ density r t (U w) * ((1/t)^2 * D) := by
  rw [effort,← square_identity r (U w) I (F w) ht hu]
  apply mul_le_mul_of_nonneg_left _ (density_nn r _ ht hu)
  have e (c : ℝ) (_hc : c ∈ spectrumRows (U w)) :
      SeaLocal.weight t c ^ 2 * area I (F w) (U w) c ≤
      (1/t)^2 * area I (F w) (U w) c :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (SeaLocal.weight_nonneg _ _)
      (SeaLocal.weight_bound ht hu c) 2) (area_nn _ _ _ _)
  apply (Finset.sum_le_sum e).trans
  rw [← Finset.mul_sum,area_total]
  exact mul_le_mul_of_nonneg_left (cap w) (sq_nonneg _)

include ht hu cap src in
theorem vacuum_weight (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
    (S : Set Ω) :
    (∫ w in S, effort r U I F t w ∂μ) ≤
      (∫ w in S, density r t (U w) ∂μ) * ((1/t)^2 * D) := by
  have i := (work_budget r μ U I F ht hu σ T src).1.integrableOn (s:=S)
  have u := (pulled_finite r μ U law t).integrableOn (s:=S)
  rw [← integral_mul_const]
  exact integral_mono i (u.mul_const _) (point_energy r U I F ht hu cap)

include ht hu hD tb cap outside src mS in
theorem vacuum_budget (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
    (v : (∫ w in S, density r t (U w) ∂μ) * D ≤
      t^2 * ((t/b)^s * M * SeaZero.volume r t)) :
    TailBudget r μ U I F s t D (amountDue D b P M s) := by
  refine exceptional_budget r μ U I F ht hu hD cap σ T src s mS tb outside
    ((vacuum_weight r μ U I F ht hu cap σ T src law S).trans ?_)
  rw [mul_left_comm,one_div,inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos ht)]
  exact v

#print axioms XuGap.SeaTrim.point_energy
#print axioms XuGap.SeaTrim.vacuum_weight
#print axioms XuGap.SeaTrim.vacuum_budget

end XuGap.SeaTrim
