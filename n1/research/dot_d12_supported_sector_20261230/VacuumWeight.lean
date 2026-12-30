import GroundCenter
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace DotD12Vacuum
variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The actual vacuum is separating for the extended center, because
the dense original word orbit determines every bounded extension. -/
theorem vacuum_separating {W : Type*} [AddCommGroup W] [Module ℂ W]
    (eval : W →ₗ[ℂ] H) (hd : DenseRange eval) (ω : H)
    (A : W →ₗ[ℂ] H →ₗ[ℂ] H) (Z : H →L[ℂ] H)
    (hread : ∀ a, Z (eval a) = A a (Z ω)) (hzero : Z ω = 0) : Z = 0 := by
  apply DotD12Extension.ext_cyclic eval hd
  intro a
  rw [hread,hzero,map_zero]
  rfl

/-- Faithfulness of the original diagonal representation plus a
separating vacuum makes the vacuum-weighted measure equivalent to the
original measure. The only coefficient read needed is the true
diagonal projection norm on measurable sets. -/
theorem vacuum_measure_equivalent
    (μ : Measure X) (w : X → ℝ≥0∞) (ω : H) (P : Set X → H →L[ℂ] H)
    (hsep : ∀ s, MeasurableSet s → P s ω = 0 → P s = 0)
    (hfaith : ∀ s, MeasurableSet s → P s = 0 → μ s = 0)
    (hread : ∀ s, MeasurableSet s →
      μ.withDensity w s = ENNReal.ofReal (‖P s ω‖ ^ 2)) :
    μ ≪ μ.withDensity w ∧ μ.withDensity w ≪ μ := by
  refine ⟨?_,withDensity_absolutelyContinuous μ w⟩
  intro s hs
  let t := toMeasurable (μ.withDensity w) s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have hzero : μ.withDensity w t = 0 := by rwa [measure_toMeasurable]
  rw [hread t ht,ENNReal.ofReal_eq_zero] at hzero
  have hn : ‖P t ω‖ = 0 := by nlinarith [norm_nonneg (P t ω)]
  exact measure_mono_null (subset_toMeasurable _ _)
    (hfaith t ht (hsep t ht (norm_eq_zero.mp hn)))

/-- The source's probability base measure is normalized by its actual
unit vacuum, not an independent chosen probability. -/
theorem vacuum_probability (μ : Measure X) (w : X → ℝ≥0∞)
    (ω : H) (P : Set X → H →L[ℂ] H)
    (hunit : ‖ω‖ = 1) (hP : P Set.univ = 1)
    (hread : ∀ s, MeasurableSet s →
      μ.withDensity w s = ENNReal.ofReal (‖P s ω‖ ^ 2)) :
    IsProbabilityMeasure (μ.withDensity w) := by
  constructor
  rw [hread _ MeasurableSet.univ,hP]
  change ENNReal.ofReal (‖ω‖ ^ 2) = 1
  simp [hunit]

/-- Equivalence forces the true vacuum weight to be nonzero almost
everywhere, so normalizing fibers does not discard any positive part. -/
theorem vacuum_weight_nonzero (μ : Measure X) (w : X → ℝ≥0∞) (hm : Measurable w)
    (h : μ ≪ μ.withDensity w) : ∀ᵐ x ∂μ, w x ≠ 0 := by
  apply h
  exact (ae_withDensity_iff hm).mpr (ae_of_all _ fun _ h => h)

/-- For an actual measurable scalar center function, vacuum
expectations are exactly integrals on the reweighted original base. -/
theorem vacuum_expectation (μ : Measure X) (w : X → ℝ≥0∞)
    (hm : Measurable w) (hfinite : ∀ᵐ x ∂μ, w x < ∞) (f : X → ℂ) :
    ∫ x, f x ∂μ.withDensity w = ∫ x, (w x).toReal • f x ∂μ :=
  integral_withDensity_eq_integral_toReal_smul hm hfinite f

end DotD12Vacuum
#print axioms DotD12Vacuum.vacuum_separating
#print axioms DotD12Vacuum.vacuum_measure_equivalent
#print axioms DotD12Vacuum.vacuum_probability
#print axioms DotD12Vacuum.vacuum_weight_nonzero
#print axioms DotD12Vacuum.vacuum_expectation

namespace DotD12Vacuum
variable {X : Type*} [MeasurableSpace X]
    (K : X → Type*) [∀ x, NormedAddCommGroup (K x)] [∀ x, NormedSpace ℂ (K x)]

/-- Normalizing the decomposed actual vacuum in each nonzero fiber. -/
noncomputable def normalized (Ω : ∀ x, K x) (x : X) : K x :=
  ((‖Ω x‖ : ℂ)⁻¹) • Ω x

theorem normalized_unit_ae (μ : Measure X) (Ω : ∀ x, K x)
    (h : ∀ᵐ x ∂μ, Ω x ≠ 0) : ∀ᵐ x ∂μ, ‖normalized K Ω x‖ = 1 := by
  filter_upwards [h] with x hx
  have hn : ‖Ω x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [normalized,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ hn

/-- The squared norm of the actual scalar-vacuum section is exactly
its scalar L² norm relative to the weighted probability. This is the
norm identity underlying Sectors (12), prior to completion. -/
theorem scalar_ground_l2 (μ : Measure X) (Ω : ∀ x, K x) (f : X → ℂ)
    (hΩ : Measurable (fun x => ENNReal.ofReal (‖Ω x‖ ^ 2))) (hf : Measurable f) :
    ∫⁻ x, ENNReal.ofReal (‖f x • Ω x‖ ^ 2) ∂μ =
      ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂μ.withDensity (fun x => ENNReal.ofReal (‖Ω x‖ ^ 2)) := by
  rw [lintegral_withDensity_eq_lintegral_mul μ hΩ (by fun_prop)]
  apply lintegral_congr
  intro x
  simp only [norm_smul, mul_pow, Pi.mul_apply]
  rw [ENNReal.ofReal_mul (by positivity),mul_comm]

end DotD12Vacuum
#print axioms DotD12Vacuum.normalized_unit_ae
#print axioms DotD12Vacuum.scalar_ground_l2

namespace DotD12Vacuum
variable {X H W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W]
  (K : X → Type*) [∀ x, NormedAddCommGroup (K x)] [∀ x, NormedSpace ℂ (K x)]

/-- The measure normalization part of Sectors Theorem 3: for the
original faithful diagonal representation, the original unit cyclic
word vacuum makes the actual norm-squared reweighting a probability
equivalent to the source measure, and the new fiber vacuum has unit
norm almost everywhere. No new sector measure is independently chosen. -/
theorem sector_base_normalization
    (μ : Measure X) (Ω : ∀ x, K x) (ω : H)
    (eval : W →ₗ[ℂ] H) (hd : DenseRange eval) (A : W →ₗ[ℂ] H →ₗ[ℂ] H)
    (P : Set X → H →L[ℂ] H)
    (hunit : ‖ω‖ = 1) (hP : P Set.univ = 1)
    (hcenter : ∀ s, MeasurableSet s → ∀ a, P s (eval a) = A a (P s ω))
    (hfaith : ∀ s, MeasurableSet s → P s = 0 → μ s = 0)
    (hm : Measurable (fun x => ENNReal.ofReal (‖Ω x‖ ^ 2)))
    (hread : ∀ s, MeasurableSet s →
      μ.withDensity (fun x => ENNReal.ofReal (‖Ω x‖ ^ 2)) s =
        ENNReal.ofReal (‖P s ω‖ ^ 2)) :
    let ν := μ.withDensity (fun x => ENNReal.ofReal (‖Ω x‖ ^ 2))
    IsProbabilityMeasure ν ∧ μ ≪ ν ∧ ν ≪ μ ∧
      (∀ᵐ x ∂ν, ‖normalized K Ω x‖ = 1) := by
  let w := fun x => ENNReal.ofReal (‖Ω x‖ ^ 2)
  have hsep : ∀ s, MeasurableSet s → P s ω = 0 → P s = 0 :=
    fun s hs hz => vacuum_separating eval hd ω A (P s) (hcenter s hs) hz
  have heq := vacuum_measure_equivalent μ w ω P hsep hfaith hread
  have hn := vacuum_weight_nonzero μ w hm heq.1
  have hΩ : ∀ᵐ x ∂μ, Ω x ≠ 0 := by
    filter_upwards [hn] with x h
    intro hz
    apply h
    simp [w,hz]
  exact ⟨vacuum_probability μ w ω P hunit hP hread,heq.1,heq.2,
    heq.2 (normalized_unit_ae K μ Ω hΩ)⟩

end DotD12Vacuum
#print axioms DotD12Vacuum.sector_base_normalization
