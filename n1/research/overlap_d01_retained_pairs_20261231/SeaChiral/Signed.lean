import SeaIsotropy.Result

/-! Recover the positive integrand from one ordered complete line on the same history. -/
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
variable (U : Ω → r.gaugeConfig) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)

def signed (t σ : ℝ) (f : Ω → Row r.geometry.n) (w : Ω) : ℝ :=
  gaugeDensity r.beta (U w) * (paired (U w) t σ (f w)).re

def cost (t : ℝ) (f : Ω → Row r.geometry.n) (w : Ω) :=
  energy r t (f w) (U w)

variable {f : Ω → Row r.geometry.n} {σ : ℝ}

include ht hu

omit [MeasurableSpace Ω] in
theorem signed_cost (w : Ω) (hw : Weyl (dual (f w)) σ) :
    signed r U t σ f w = t * cost r U t f w := by
  unfold signed cost energy density work
  by_cases g : gaugeDensity r.beta (U w) = 0
  · simp [g]
  rw [read_diagonal (show Active r.beta (U w) t from ⟨g,ht,hu⟩) hw]
  ring

omit [MeasurableSpace Ω] in
theorem cost_nonneg (w : Ω) : 0 ≤ cost r U t f w :=
  mul_nonneg (density_nn r (U w) ht hu) (sq_nonneg _)

theorem paired_integral (hf : ∀ᵐ w ∂μ, Weyl (dual (f w)) σ) :
    (∫ w, signed r U t σ f w ∂μ) = t * ∫ w, cost r U t f w ∂μ := by
  rw [← integral_const_mul]
  exact integral_congr_ae (hf.mono fun w hw => signed_cost r U ht hu w hw)

theorem cost_integrable (hf : ∀ᵐ w ∂μ, Weyl (dual (f w)) σ)
    (hi : Integrable (signed r U t σ f) μ) : Integrable (cost r U t f) μ := by
  apply (hi.const_mul t⁻¹).congr
  filter_upwards [hf] with w hw
  simp only [signed_cost r U ht hu w hw,← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]

#print axioms XuGap.SeaChiral.signed
#print axioms XuGap.SeaChiral.cost
#print axioms XuGap.SeaChiral.signed_cost
#print axioms XuGap.SeaChiral.cost_nonneg
#print axioms XuGap.SeaChiral.paired_integral
#print axioms XuGap.SeaChiral.cost_integrable

end XuGap.SeaChiral
