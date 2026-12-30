import Mathlib

/-! # Integration over the fiber of a map, and functions with values in a finite-dimensional algebra -/
namespace Paper
open MeasureTheory
/-- Integration of `f` over the fibers of `B`. -/
lemma push_down {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} [IsFiniteMeasure μ] {B : X → Y}
    (hB : Measurable B) (f : X → ℂ) (hf : Integrable f μ) : ∃ h : Y → ℂ, Measurable h ∧ Integrable h (μ.map B) ∧
      ∀ g : Y → ℂ, Measurable g → (∃ C, ∀ y, ‖g y‖ ≤ C) → ∫ y, h y*g y ∂(μ.map B)=∫ x, f x*g (B x) ∂μ := by
  have le : MeasurableSpace.comap B inferInstance ≤ ‹MeasurableSpace X› := hB.comap_le
  have s : StronglyMeasurable[MeasurableSpace.comap B inferInstance] (μ[f|MeasurableSpace.comap B inferInstance]) := stronglyMeasurable_condExp
  obtain ⟨h,mh,e⟩ := StronglyMeasurable.exists_eq_measurable_comp s
  have ih : Integrable h (μ.map B) := by
    rw [integrable_map_measure mh.aestronglyMeasurable hB.aemeasurable]
    have : Integrable (μ[f|MeasurableSpace.comap B inferInstance]) μ := integrable_condExp
    rwa [e] at this
  refine ⟨h,mh.measurable,ih,fun g mg ⟨C,hC⟩ => ?_⟩
  have im := integral_map (μ:=μ) (f:=fun y => h y*g y) hB.aemeasurable (mh.mul mg.stronglyMeasurable).aestronglyMeasurable
  rw [im]
  have sg : StronglyMeasurable[MeasurableSpace.comap B inferInstance] (g ∘ B) :=
    (mg.comp (comap_measurable B)).stronglyMeasurable
  have ig : Integrable (fun x => f x*g (B x)) μ := hf.mul_bdd (c:=C) (mg.comp hB).aestronglyMeasurable (ae_of_all _ fun x => hC _)
  have p := condExp_stronglyMeasurable_bilin_of_bound (μ:=μ) (ContinuousLinearMap.mul ℝ ℂ) le sg hf C (ae_of_all _ fun x => hC _)
  refine Eq.trans ?_ (integral_condExp le)
  refine integral_congr_ae ?_
  have q : (fun x => f x*g (B x))=fun x => (ContinuousLinearMap.mul ℝ ℂ) ((g ∘ B) x) (f x) := by funext x; exact mul_comm _ _
  rw [q]
  filter_upwards [p] with x hx
  refine Eq.trans ?_ hx.symm
  have := congrFun e x
  change h (B x)*g (B x)=g (B x)*_
  rw [this,mul_comm]; rfl
end Paper
