import SeaMeasured.Weyl
import SeaMeasured.Integrate

/-! The measured word uses the original vacuum and the partner of the second row. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaMeasured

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
variable (r : FixedRegulator) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable (U : Ω → r.gaugeConfig) {ι : Type*} (I : Finset ι)
variable (F : ι → Ω → Row r.geometry.n) (z : ι → ℝ)
variable {f h : Ω → Row r.geometry.n} {t y : ℝ}
def word (t σ : ℝ) (f h : Ω → Row r.geometry.n) (w : Ω) : ℝ :=
  gaugeDensity r.beta (U w) *
    (vacuum (U w) t * ((σ:ℂ) * line (center (U w) t) (f w) (spinRow (h w)))).re

variable {σ : ℝ} (ht : 0 < t) (hu : t ≤ 1)
include ht hu

omit [MeasurableSpace Ω] in
theorem word_eq (w : Ω) (p : Weyl (dual (f w)) σ) (q : Weyl (dual (h w)) σ) :
    word r U t σ f h w = t * gram r U t f h w := by
  unfold word gram density
  by_cases e : gaugeDensity r.beta (U w) = 0
  · simp [e]
  rw [mixed_line (show Active r.beta (U w) t from ⟨e,ht,hu⟩) p q,Complex.mul_re,
    ActualU2VacuumSign.vacuum_im_zero _ _ e,zero_mul,sub_zero,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem ordered (i j : ι) (p : ∀ᵐ w ∂μ, Weyl (dual (F i w)) σ)
    (q : ∀ᵐ w ∂μ, Weyl (dual (F j w)) σ) :
    (∫ w, word r U t σ (F i) (F j) w ∂μ) = t * entry r μ U F t i j := by
  rw [entry,← integral_const_mul]
  exact integral_congr_ae ((p.and q).mono fun w a => word_eq r U ht hu w a.1 a.2)

theorem gram_finite (p : ∀ᵐ w ∂μ, Weyl (dual (f w)) σ)
    (q : ∀ᵐ w ∂μ, Weyl (dual (h w)) σ) (hf : Integrable (word r U t σ f h) μ) :
    Integrable (gram r U t f h) μ := by
  apply (hf.const_mul t⁻¹).congr
  filter_upwards [p,q] with w a b
  rw [word_eq r U ht hu w a b,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]

#print axioms XuGap.SeaMeasured.word
#print axioms XuGap.SeaMeasured.word_eq
#print axioms XuGap.SeaMeasured.ordered
#print axioms XuGap.SeaMeasured.gram_finite

end XuGap.SeaMeasured
