import SectorGap.FreeSamples
import PhysicalSector.FreeRank

/-!
# Free samples without a family assumption

The all-weight inequality is PhysicalSector.free_rank_all, from the
parallel proof in #2121 adopted by #2126. The two applications have
identical LatticeGap and LatticeDag trees. Obtain both the finite
test on the original labels and the literal #2105 predicate here.
-/

noncomputable section
open GoT LatticeGap Module LatticeDag LatticeDag.FieldNodes
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace SectorGap.FreeSamples

theorem all_weights : Bound := fun n => PhysicalSector.free_rank_all n

theorem samples : Samples := bound_iff.mpr all_weights

theorem independent : FreeIndependent := independent_iff.mpr samples

theorem lifted : Lift := lift_iff.mpr samples

/-- A finite separating experiment at each dimension, retaining
classical evaluation of the invariant raw words. -/
theorem finite_lift (n : ℕ) :
    ∃ (L : Low n →ₗ[ℂ] polyDim n) (s : Finset Source), s.card ≤ dimF n ∧
      ∀ V, (∀ Φ ∈ s, Φ.1.value (L V) = 0) → V = 0 := by
  obtain ⟨L,g⟩ := lifted n
  let tests := fun Φ : Source =>
    LinearMap.ker (Φ.1.value.toLinearMap ∘ₗ (polyDim n).subtype ∘ₗ L)
  exact ⟨L, FiniteRank.finite_detect tests g⟩

#print axioms SectorGap.FreeSamples.all_weights
#print axioms SectorGap.FreeSamples.samples
#print axioms SectorGap.FreeSamples.independent
#print axioms SectorGap.FreeSamples.lifted
#print axioms SectorGap.FreeSamples.finite_lift
end SectorGap.FreeSamples
