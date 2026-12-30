import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Topology.DenseEmbedding
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Complex.Basic

open MeasureTheory Set

namespace DotD12FieldRelations
variable {X : Type*} [MeasurableSpace X]
variable {I J A B : Type*} [Countable I] [Countable J]

/-- Sectors, Theorem 3 proof, "The fields": all countably indexed
bounded energy-sandwiched relation identities hold on one conull set. -/
theorem countable_field_relations (μ : Measure X) (P : I → J → X → Prop)
    (h : ∀ i j, ∀ᵐ x ∂μ, P i j x) :
    ∀ᵐ x ∂μ, ∀ i j, P i j x := by
  exact ae_all_iff.mpr (fun i => ae_all_iff.mpr (h i))

/-- Once the countable family has been synchronized, the actual
continuous parameter extensions agree for every parameter in each
of the same almost-everywhere fibers. The target may vary by fiber. -/
theorem continuous_parameter_relations (μ : Measure X)
    [TopologicalSpace A] (Y : X → Type*)
    [∀ x, TopologicalSpace (Y x)] [∀ x, T2Space (Y x)]
    (d : I → A) (hd : DenseRange d)
    (F G : (x : X) → A → Y x)
    (hF : ∀ᵐ x ∂μ, Continuous (F x))
    (hG : ∀ᵐ x ∂μ, Continuous (G x))
    (hEq : ∀ i, ∀ᵐ x ∂μ, F x (d i) = G x (d i)) :
    ∀ᵐ x ∂μ, ∀ a, F x a = G x a := by
  filter_upwards [ae_all_iff.mpr hEq, hF, hG] with x hx hf hg
  intro a
  have hm : ∀ a ∈ Set.range d, F x a = G x a := by
    rintro _ ⟨i, rfl⟩
    exact hx i
  exact hd.induction hm (isClosed_eq hf hg) a

/-- Equality of decomposed bounded operators on each countable dense
fundamental/cyclic family suffices for equality on every fiber vector,
on a common conull set. No existence of decomposable fields is assumed
or proved by this implication. -/
theorem bounded_fiber_relation_from_core (μ : Measure X)
    (H K : X → Type*)
    [∀ x, NormedAddCommGroup (H x)] [∀ x, NormedSpace ℂ (H x)]
    [∀ x, NormedAddCommGroup (K x)] [∀ x, NormedSpace ℂ (K x)]
    (d : (x : X) → I → H x)
    (F G : (x : X) → H x →L[ℂ] K x)
    (hd : ∀ᵐ x ∂μ, DenseRange (d x))
    (h : ∀ i, ∀ᵐ x ∂μ, F x (d x i) = G x (d x i)) :
    ∀ᵐ x ∂μ, F x = G x := by
  filter_upwards [ae_all_iff.mpr h, hd] with x hx hdx
  ext v
  have hm : ∀ v ∈ Set.range (d x), F x v = G x v := by
    rintro _ ⟨i, rfl⟩
    exact hx i
  exact hdx.induction hm (isClosed_eq (F x).continuous (G x).continuous) v

#print axioms countable_field_relations
#print axioms continuous_parameter_relations
#print axioms bounded_fiber_relation_from_core
end DotD12FieldRelations
