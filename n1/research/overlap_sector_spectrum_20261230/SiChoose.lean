import SiCut

/-!
# A pair of distinct points outside any prescribed null set
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {f : C(X,ℂ)} {σ : X ≃ₜ X}

theorem choose_pair (p : MeasurePreserving σ μ μ) {A B : Set X} (e : Exchange μ f σ A B)
    {N : Set X} (n : μ N = 0) : ∃ x, x ∉ N ∧ σ x ∉ N ∧ x ≠ σ x ∧
      f x ≠ 0 ∧ f (σ x) ≠ 0 ∧ f x ≠ f (σ x) := by
  obtain ⟨_,_,_,_,r,m,_,h⟩ := e
  have y : μ (N ∪ (σ ⁻¹' N)) = 0 :=
    measure_union_null n ((p.measure_preimage (NullMeasurableSet.of_null n)).trans n)
  have j : ¬ A ⊆ N ∪ (σ ⁻¹' N) := fun u => m.ne' (measure_mono_null u y)
  obtain ⟨x,k,q⟩ := Set.not_subset.mp j
  have u := h x k (σ x) (show x ∈ σ ⁻¹' B from r.symm ▸ k)
  exact ⟨x,fun v => q (Or.inl v),fun v => q (Or.inr v),
    fun t => u.2.2 (congrArg f t),u⟩

#print axioms SectorSign.choose_pair
end SectorSign
