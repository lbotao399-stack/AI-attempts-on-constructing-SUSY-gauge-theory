import XuGap.PairValue
import XuGap.TensorSlots
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Interpolate a finite-dimensional orbit by its actual values

In particular both fields in an ordered pair can use the same rotation.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {X V : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V]

theorem orbit_samples {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {f : X → E} (hf : Continuous f) :
    ∃ (n : ℕ) (u : Fin n → X) (c : Fin n → X → ℂ),
      (∀ i, Continuous (c i)) ∧ ∀ x, (∑ i, c i x • f (u i)) = f x := by
  obtain ⟨v,hv,hs,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (range f)
  choose u hu using hv
  let D := Submodule.span ℂ (range v)
  have h (x : X) : f x ∈ D := by
    unfold D
    rw [hs]
    exact Submodule.subset_span (mem_range_self x)
  let g : X → D := fun x => ⟨f x,h x⟩
  have hg : Continuous g := hf.subtype_mk h
  let b := Basis.span hi
  refine ⟨_,u,fun i x => b.coord i (g x),
    fun i => (b.coord i).continuous_of_finiteDimensional.comp hg,fun x => ?_⟩
  have he := congrArg D.subtype (b.sum_repr (g x))
  rw [map_sum] at he
  simp only [map_smul,Submodule.subtype_apply,b,Basis.span_apply] at he
  simp only [hu,Basis.coord_apply]
  exact he

def FiniteOrbit (f : X → V) : Prop :=
  ∃ (n : ℕ) (u : Fin n → V) (c : Fin n → X → ℂ),
    (∀ i, Continuous (c i)) ∧ ∀ x, (∑ i, c i x • u i) = f x

#print axioms XuGap.orbit_samples

end XuGap
