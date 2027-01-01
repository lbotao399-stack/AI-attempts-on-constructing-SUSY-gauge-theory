import Su2Spatial.Marginal
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! The countable family is chosen *inside* each fixed uniform bound,
so that approximation in the reference law transfers to the physical
marginals. Representatives are actual Borel functions. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

variable {X : Type} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]

theorem integral_of_bound {f : X → ℂ} (hf : Measurable f) {M : ℝ} (h : ∀ x, ‖f x‖ ≤ M) :
    Integrable f ν := by
  apply (integrable_const (μ:=ν) M).mono hf.aestronglyMeasurable
  exact Eventually.of_forall fun x => (h x).trans (le_abs_self M)

theorem bounded_borel_dense [MeasurableSpace.CountablyGenerated X] (ν : Measure X)
    [IsFiniteMeasure ν] (M : ℝ) :
    ∃ D : Set (X → ℂ), D.Countable ∧
      (∀ f ∈ D, Measurable f ∧ ∀ x, ‖f x‖ ≤ M) ∧
      ∀ f : X → ℂ, Measurable f → (∀ x, ‖f x‖ ≤ M) →
        ∀ ε : ℝ, 0 < ε → ∃ g ∈ D, (∫ x, ‖f x - g x‖ ∂ν) < ε := by
  classical
  letI : Fact ((1:ENNReal) ≠ ⊤) := ⟨by simp⟩
  let A := {f : X → ℂ | Measurable f ∧ ∀ x, ‖f x‖ ≤ M}
  let E : A → Lp ℂ 1 ν := fun f =>
    (integral_of_bound (ν:=ν) f.2.1 f.2.2).toL1 f.1
  obtain ⟨D,hD,hc,hd⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace (Set.range E)).exists_countable_dense_subset
  letI : Countable D := hc.to_subtype
  have h : ∀ v : D, ∃ f : A, E f = v.1 := fun v => hD v.2
  choose F hF using h
  refine ⟨Set.range (fun v => (F v).1),Set.countable_range _,?_,?_⟩
  · rintro _ ⟨v,rfl⟩
    exact (F v).2
  intro f hm hb ε hε
  let x : A := ⟨f,hm,hb⟩
  obtain ⟨v,hv,hlt⟩ := Metric.mem_closure_iff.mp (hd (Set.mem_range_self x)) ε hε
  let y := F ⟨v,hv⟩
  refine ⟨y.1,⟨⟨v,hv⟩,rfl⟩,?_⟩
  have he : E y = v := hF ⟨v,hv⟩
  rw [← he,dist_eq_norm] at hlt
  have hu := integral_of_bound (ν:=ν) hm hb
  have hw := integral_of_bound (ν:=ν) y.2.1 y.2.2
  have hl : ‖hu.toL1 f - hw.toL1 y.1‖ < ε := hlt
  rw [← Integrable.toL1_sub,L1.norm_eq_integral_norm] at hl
  apply lt_of_eq_of_lt _ hl
  apply integral_congr_ae
  filter_upwards [(hu.sub hw).coeFn_toL1] with a ha
  rw [ha,Pi.sub_apply]

end Thermal.Su2Construction
end
