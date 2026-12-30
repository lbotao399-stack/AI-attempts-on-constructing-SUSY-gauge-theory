import SeaRecords.Representation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! A complex conditional mean, defined by real conditional expectations. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRecords

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots SeaGeometry SeaWidths
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator
variable {X : Type*} {m m₀ : MeasurableSpace X} {μ : @Measure X m₀}
variable {q z : X → ℂ}

def mean (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) (x : X) : ℂ :=
  (μ[fun t => (z t).re | m] x : ℂ) + (μ[fun t => (z t).im | m] x : ℂ) * Complex.I

theorem mean_meas (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) :
    Measurable[m] (mean μ m z) :=
  (Complex.continuous_ofReal.measurable.comp stronglyMeasurable_condExp.measurable).add
    ((Complex.continuous_ofReal.measurable.comp
      stronglyMeasurable_condExp.measurable).mul_const _)

theorem mean_int (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) :
    Integrable (mean μ m z) μ := by
  have hr : Integrable (μ[fun x => (z x).re|m]) μ := integrable_condExp
  have hi : Integrable (μ[fun x => (z x).im|m]) μ := integrable_condExp
  exact hr.ofReal.add (hi.ofReal.mul_const Complex.I)

theorem pairing_real [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {a b : X → ℝ} (ha : Measurable[m] a) (hb : Integrable b μ)
    (h : ∀ x, ‖a x‖ ≤ 1) :
    ∫ x, a x * b x ∂μ = ∫ x, a x * (μ[b|m]) x ∂μ := by
  have hi : Integrable (a * b) μ :=
    hb.bdd_mul (ha.mono hm le_rfl).aestronglyMeasurable ⟨1,h⟩
  exact (integral_condExp (μ := μ) (f := a * b) hm).symm.trans
    (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left ha.stronglyMeasurable hi hb))

theorem re_mean (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) (x : X) :
    (mean μ m z x).re = μ[fun t => (z t).re|m] x := by simp [mean]

theorem im_mean (μ : @Measure X m₀) (m : MeasurableSpace X) (z : X → ℂ) (x : X) :
    (mean μ m z x).im = μ[fun t => (z t).im|m] x := by simp [mean]

#print axioms XuGap.SeaRecords.mean
#print axioms XuGap.SeaRecords.mean_meas
#print axioms XuGap.SeaRecords.mean_int
#print axioms XuGap.SeaRecords.pairing_real
#print axioms XuGap.SeaRecords.re_mean
#print axioms XuGap.SeaRecords.im_mean

end XuGap.SeaRecords
