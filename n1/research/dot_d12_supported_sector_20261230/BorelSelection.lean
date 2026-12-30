import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open Set MeasureTheory Measure
open scoped ENNReal
namespace DotD12Borel

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated Y]

/-- The simultaneous good Borel subset embeds measurably under the
injective coordinate map; no global injectivity is assumed. -/
theorem restricted_embedding {F : X → Y} {G : Set X} (hG : MeasurableSet G)
    (hF : Measurable F) (hinj : InjOn F G) :
    MeasurableEmbedding (G.restrict F) :=
  { injective := injOn_iff_injective.1 hinj
    measurable := hF.comp measurable_subtype_coe
    measurableSet_image' := by
      intro u hu
      have A : MeasurableSet (((↑) : G → X) '' u) :=
        (MeasurableEmbedding.subtype_coe hG).measurableSet_image.2 hu
      have B : MeasurableSet (F '' ((↑) : G → X) '' u) :=
        A.image_of_measurable_injOn hF (hinj.mono (Subtype.coe_image_subset G u))
      rwa [← image_comp] at B }

/-- An actual measurable equivalence to the image (the range of the
restricted coordinate map), including measurable inverse. -/
noncomputable def good_equiv {F : X → Y} {G : Set X}
    (hG : MeasurableSet G) (hF : Measurable F) (hinj : InjOn F G) :
    G ≃ᵐ range (G.restrict F) :=
  (restricted_embedding hG hF hinj).equivRange

theorem good_equiv_forward {F : X → Y} {G : Set X}
    (hG : MeasurableSet G) (hF : Measurable F) (hinj : InjOn F G) (x : G) :
    ((good_equiv hG hF hinj x : range (G.restrict F)) : Y) = F x := by
  simp [good_equiv]

/-- The good image is Borel and conull for the exact pushforward,
without claiming that arbitrary fibers outside G are absent. -/
theorem good_image_full (μ : Measure X) [IsProbabilityMeasure μ]
    {F : X → Y} {G : Set X} (hG : MeasurableSet G)
    (hF : Measurable F) (hinj : InjOn F G) (hfull : μ G = 1) :
    MeasurableSet (F '' G) ∧ μ.map F (F '' G) = 1 := by
  have hY : MeasurableSet (F '' G) := hG.image_of_measurable_injOn hF hinj
  refine ⟨hY, ?_⟩
  rw [Measure.map_apply hF hY]
  apply le_antisymm
  · simpa using measure_mono (μ := μ) (subset_univ (F ⁻¹' (F '' G)))
  · rw [← hfull]
    exact measure_mono (fun x hx => mem_image_of_mem F hx)

/-- Choose the initial compact set inside the full good image of the
fixed pushforward, with arbitrary threshold below one. -/
theorem good_image_compact (μ : Measure X) [IsProbabilityMeasure μ]
    [TopologicalSpace Y] {F : X → Y} {G : Set X}
    [InnerRegularCompactLTTop (μ.map F)]
    (hG : MeasurableSet G) (hF : Measurable F) (hinj : InjOn F G)
    (hfull : μ G = 1) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ K : Set Y, K ⊆ F '' G ∧ IsCompact K ∧ a < μ.map F K := by
  obtain ⟨hY, hmass⟩ := good_image_full μ hG hF hinj hfull
  have hfinite : μ.map F (F '' G) ≠ ∞ := by rw [hmass]; simp
  have hlt : a < μ.map F (F '' G) := by rwa [hmass]
  exact hY.exists_lt_isCompact_of_ne_top hfinite hlt

end DotD12Borel
#print axioms DotD12Borel.restricted_embedding
#print axioms DotD12Borel.good_equiv
#print axioms DotD12Borel.good_equiv_forward
#print axioms DotD12Borel.good_image_full
#print axioms DotD12Borel.good_image_compact
