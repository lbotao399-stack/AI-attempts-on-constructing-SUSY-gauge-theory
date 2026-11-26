-- SPDX-License-Identifier: Apache-2.0
import YM.OS.Dynamics
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open OS Word MeasureTheory Set
open scoped Topology NNReal InnerProductSpace

/-- Both translations in a joint energy-momentum measurement act on the
    original future words in the specified chamber. -/
theorem space_heat_gram {G : Gauge} {L : Register G} {S : Table L} {a : Axis}
    (C : Chamber S a) (p q : Future L a) (t : ℝ≥0) (u : Cross a) :
    inner ℂ (C.GNS.plant p) (C.flow.E t (C.flow.U u (C.GNS.plant q))) =
      S.gram a p.val (travel (over q u) t).val := by
  rw [← C.across, ← C.atBirth, C.GNS.measure]

/-- A bounded family of positive exponential integrals confines the
    support of the damped probability to the specified closed half-space. -/
theorem support_of_bounded_exponential {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Continuous f) (B : ℝ)
    (finite : ∀ t : ℝ, 1 ≤ t → Integrable (fun x => Real.exp (t * f x)) μ)
    (bound : ∀ t : ℝ, 1 ≤ t → (∫ x, Real.exp (t * f x) ∂μ) ≤ B) :
    μ.support ⊆ {x | f x ≤ 0} := by
  intro x hx
  by_contra h
  change ¬ f x ≤ 0 at h
  have pos := lt_of_not_ge h
  let d := f x / 2
  have hd : 0 < d := half_pos pos
  let U := {y | d < f y}
  have opened : IsOpen U := isOpen_lt continuous_const hf
  have mass : 0 < μ U :=
    (Measure.mem_support_iff_forall x).mp hx _ (opened.mem_nhds (half_lt_self pos))
  have hm : 0 < μ.real U := ENNReal.toReal_pos mass.ne' (measure_ne_top μ U)
  let t := max 1 ((B + 1) / (μ.real U * d))
  have ht : 1 ≤ t := le_max_left ..
  have slope : B + 1 ≤ t * (μ.real U * d) :=
    (div_le_iff₀ (mul_pos hm hd)).mp (le_max_right ..)
  have low : μ.real U * (t*d) ≤ B := calc
    _ = ∫ _ in U, t*d ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ y in U, Real.exp (t*f y) ∂μ :=
      setIntegral_mono_on (integrable_const _) (finite t ht).integrableOn opened.measurableSet
        fun y hy => (mul_le_mul_of_nonneg_left (le_of_lt hy) (by linarith)).trans
          (by linarith [Real.add_one_le_exp (t*f y)])
    _ ≤ ∫ y, Real.exp (t*f y) ∂μ :=
      setIntegral_le_integral (finite t ht) (ae_of_all _ fun _ => Real.exp_nonneg _)
    _ ≤ B := bound t ht
  linarith [show μ.real U * (t*d) = t*(μ.real U*d) by ring]

end YM.OctoberReview
#print axioms YM.OctoberReview.space_heat_gram
#print axioms YM.OctoberReview.support_of_bounded_exponential
