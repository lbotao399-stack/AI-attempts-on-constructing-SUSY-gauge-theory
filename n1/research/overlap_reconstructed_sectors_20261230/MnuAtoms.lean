import MnuReport

/-!
# The mass of rejected cells is a finite sum
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open ReconstructedSectors MeasurableSpace ProbabilityTheory
namespace SourcedLimits
variable {T : Theory}

theorem failedMass_eq {X : Type} [MeasurableSpace X] [CountablyGenerated X]
    (μ : Measure X) (q : ℕ) (p : Set X → Prop) :
    failedMass μ q p = μ {x | p (countablePartitionSet q x)} := by
  classical
  let f := (finite_countablePartition X q).toFinset.filter p
  have hf (D : Set X) : D ∈ f ↔ D ∈ countablePartition X q ∧ p D := by
    simp [f]
  have d : Set.PairwiseDisjoint (↑f : Set (Set X)) (fun D => D) := by
    intro D hD E hE ne
    exact disjoint_countablePartition ((hf D).mp hD).1 ((hf E).mp hE).1 ne
  have m : ∀ D ∈ f, MeasurableSet D := fun D hD =>
    measurableSet_countablePartition q ((hf D).mp hD).1
  have e : {x | p (countablePartitionSet q x)} = ⋃ D ∈ f, D := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, exists_prop, hf]
    exact ⟨fun h => ⟨_,⟨countablePartitionSet_mem q x,h⟩,mem_countablePartitionSet q x⟩,
      fun ⟨D,⟨hd,h⟩,hx⟩ => (countablePartitionSet_of_mem hd hx).symm ▸ h⟩
  rw [e,measure_biUnion_finset d m]
  rfl

#print axioms SourcedLimits.failedMass_eq
end SourcedLimits
