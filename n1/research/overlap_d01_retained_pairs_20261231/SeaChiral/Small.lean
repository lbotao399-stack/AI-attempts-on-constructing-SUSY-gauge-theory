import SeaChiral.Uniform

/-! Absolute size of a whole record when the signed source has a small Taylor norm. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (σ : ι → ℝ) (F : Ω → ι → Row r.geometry.n)
variable {t a R : ℝ} {M : ι → ℝ} {b : ℂ}
variable (law : MeasurePreserving U μ (linkMeasure r.geometry.n))
variable (h : Inputs r μ U I σ F t a R M b)

include h

theorem source_nonneg : 0 ≤ ∑ i ∈ I, M i := by
  have z := (mul_nonneg h.mesh.le (integral_nonneg (μ:=μ)
    (effort_nonneg r μ U I σ F h))).trans (effort_budget r μ U I σ F h)
  have p := nonneg_of_mul_nonneg_left z (normalizer r h.active h.unit)
  exact nonneg_of_mul_nonneg_right p (by norm_num)

include law

theorem amount_small {D δ P : ℝ} (hd : 0 ≤ D) (hp : 0 < δ)
    (hs : (∑ i ∈ I, M i) ≤ δ^2 * P) :
    ∃ A : Ω → ℝ, Integrable A μ ∧
      (∫ w, A w ∂μ) ≤ (D/2+P)*δ*SeaZero.volume r t ∧
      ∀ w, 0 ≤ A w ∧ ∀ p : Scan I (U w) t (a*D), amount r I (F w) (U w) p ≤ A w := by
  have he := inv_pos.mpr hp
  have hk := mul_pos h.mesh he
  obtain ⟨j,e⟩ := paid r μ U I σ F h _ (pulled_finite r μ U law t) (D:=D) he
  refine ⟨_,j,?_,fun w => ⟨split_nonneg (density_nn r (U w) h.active h.unit)
    (effort_nonneg r μ U I σ F h w) (mul_nonneg h.mesh.le hd) hk,
    amount_le r I (F w) (U w) h.active h.unit hk⟩⟩
  rw [pulled_mass r μ U law] at e
  apply e.trans
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs he.le) (normalizer r h.active h.unit).le))
  apply le_of_eq
  field_simp
  ring

#print axioms XuGap.SeaChiral.source_nonneg
#print axioms XuGap.SeaChiral.amount_small

end XuGap.SeaChiral
