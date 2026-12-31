import SeaTrim.Joint

/-! The mass path uses the original denominator, either frozen at the right endpoint or evaluated at the running mass. -/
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

variable (srcB : TailBudget r μ U I F s t D M)

include ht hu hD ha meas srcB in
theorem fixed_path :
    PathBound t (price s a D * M) (turns (s+2))
      (fun x => (∫ w, observe r U I F s G b j w x ∂μ) / (SeaZero.volume r t:ℂ)) := by
  obtain ⟨A,i,l,h⟩ := majorized r μ U I F ht hu hD s G ha j srcB b
  exact almost_fixed μ A _ i (turns_nn _) h meas (normalizer r ht hu) l

include ht hu hD ha meas srcB in
theorem varying_path {Q : ℝ} (m : 0 ≤ M) (q : SeaZero.volume r t ≤ Q * SeaZero.volume r 0) :
    PathBound t (price s a D * M * Q) (1+turns (s+2))
      (SeaFour.observed r μ (observe r U I F s G b j)) := by
  obtain ⟨A,i,l,h⟩ := majorized r μ U I F ht hu hD s G ha j srcB b
  refine almost_varying r μ ht hu A _ i (turns_nn _) h meas (l.trans ?_)
  rw [mul_assoc (price s a D * M)]
  exact mul_le_mul_of_nonneg_left q (mul_nonneg (price_nn hD s ha) m)

def UniformTail (t D B : ℝ) : Prop :=
  ∀ᵐ w ∂μ, massSq r I (F w) ≤ D ∧ ∃ H R,
    Split I (F w) H R 4 (U w) ∧ action r I R (U w) t ≤ B

include ht hu src in
theorem from_singletons {B : ℝ} (p : 0 ≤ B) (law : UniformTail r μ U I F t D B) :
    TailBudget r μ U I F s t D (P * B^s) := by
  obtain ⟨i,l⟩ := work_budget r μ U I F ht hu σ T src
  refine ⟨fun w => effort r U I F t w * B^s,i.mul_const _,?_,?_⟩
  · rw [integral_mul_const,mul_right_comm P]
    exact mul_le_mul_of_nonneg_right l (pow_nonneg p _)
  apply law.mono
  rintro w ⟨u,H,R,o,e⟩
  exact ⟨u,H,R,o,mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (action_nn r (U w) I R t) e s) (effort_nn r U I F ht hu w)⟩

#print axioms XuGap.SeaTrim.fixed_path
#print axioms XuGap.SeaTrim.varying_path
#print axioms XuGap.SeaTrim.UniformTail
#print axioms XuGap.SeaTrim.from_singletons

end XuGap.SeaTrim
