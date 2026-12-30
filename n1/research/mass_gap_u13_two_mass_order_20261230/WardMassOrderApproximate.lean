import XuGap.WardMassOrderProduct
import XuGap.WardMassOrderTolerance

/-!
# Imperfect measurements on the original pair of independent links
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01 XuGap.Measured.Sea XuGap.WardDefect
namespace XuGap.WardMassOrder

variable (r : XuGap.ActualU1FiniteRegulator) {v h : ℝ}

def joint (v h : ℝ) := (endpointLaw r v (-h)).prod (endpointLaw r v h)

theorem observed (hs : small v h)
    {p q b : r.gaugeConfig × r.gaugeConfig → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hi : Integrable b (joint r v h)) (hb : ∀ x, 0 ≤ b x)
    {e d : ℝ} (hl : ∀ x, b x < 1 → p x ≤ score v h x.1 + e)
    (hu : ∀ x, b x < 1 → score v h x.2 ≤ q x + d) (c : ℝ) :
    compareAt (joint r v h) p q c ≤ reversal r v h (c+e+d) + ∫ z, b z ∂joint r v h := by
  letI := endpoint_prob r hs
  letI := endpoint_prob r (small_neg hs)
  have hf := (score_cont (n := r.geometry.n) h hs.1 (central_lt hs)).measurable
  rw [reversal_eq r hs]
  exact comparison_error (μ := (endpointLaw r v (-h)).prod (endpointLaw r v h))
    (hf.comp measurable_fst) hq (hf.comp measurable_snd) hp hi hb hl hu c

#print axioms XuGap.WardMassOrder.joint
#print axioms XuGap.WardMassOrder.observed

end XuGap.WardMassOrder
