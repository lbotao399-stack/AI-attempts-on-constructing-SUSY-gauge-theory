import Su2Construction.Density

/-! The original arbitrary-rank normalized requests, before and after a link
translation. The denominator is fixed. The Haar derivative is first computed
with the complete density on the numerator side. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

variable (r : FixedRegulator) (R : LinkRotation r.geometry.n) (m : ℝ)
    (q : ActualU1FiniteSourceRequest r) (c : r.gaugeConfig → ℂ)

theorem translated_request (t : ℝ) :
    (∫ U, movingWord r.beta m q.rows c (R.g t * U) ∂linkMeasure r.geometry.n) /
      denominator (n := r.geometry.n) r.beta m = measured r m q c Set.univ := by
  rw [translate_links,← integral_div]
  simp only [measured,coefficient,Measure.restrict_univ,movingWord,gaugeFactor,mul_div_assoc]

theorem translated_derivative (hm : 0 ≤ m)
    (hf : ∀ U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0},
      ∀ i j, Along R.flow (fun V => q.rows V i j) U)
    (hc : ∀ U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0}, Along R.flow c U)
    (t : ℝ) :
    (∀ U, HasDerivAt (fun s => movingWord r.beta m q.rows c (R.g s * U))
        (movingHit R r.beta m q.rows c (R.g t * U)) t) ∧
    HasDerivAt (fun s => (∫ U, movingWord r.beta m q.rows c (R.g s * U) ∂linkMeasure r.geometry.n))
      (∫ U, movingHit R r.beta m q.rows c (R.g t * U) ∂linkMeasure r.geometry.n) t ∧
    (∫ U, movingHit R r.beta m q.rows c (R.g t * U) ∂linkMeasure r.geometry.n) = 0 ∧
    measured r m q c Set.univ * denominator (n := r.geometry.n) r.beta m =
      ∫ U, movingWord r.beta m q.rows c (R.g t * U) ∂linkMeasure r.geometry.n := by
  have he := (haar_undivided r R m q.rows c hf hc).2.2.2.2
  refine ⟨shift_derivative _ R.shift _ _ (fun U =>
    (supported_derivative r R m q.rows c hf hc U).2) t,?_,?_,?_⟩
  · simp only [translate_links,he]
    exact hasDerivAt_const _ _
  · rw [translate_links,he]
  · rw [← translated_request r R m q c t,div_mul_cancel₀ _ (denominator_ne r m hm)]

end XuGap.Su2Construction
end
