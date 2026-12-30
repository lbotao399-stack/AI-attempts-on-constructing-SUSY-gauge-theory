import LiHull

/-!
# A positive event is a point mass or has a positive binary split
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {T : Theory}

theorem topology : TopologyClaim := by
  intro T s X t c y m x S g μ b r l
  have p := full_support g s b r
  have q := (indicators s g μ b r l).2
  refine ⟨q,open_hull p q,atom p q,?_⟩
  intro A a h
  obtain ⟨D,⟨d,e⟩,_⟩ := q _ a
  have n : D.Nonempty := Set.nonempty_iff_ne_empty.mpr fun k => by
    rw [← measure_congr e,k,measure_empty] at h
    exact lt_irrefl _ h
  obtain ⟨z,i⟩ := n
  by_cases j : D ⊆ {z}
  · have u := Set.Subset.antisymm j (Set.singleton_subset_iff.mpr i)
    exact Or.inl ⟨z,e.symm.trans (Filter.EventuallyEq.of_eq u)⟩
  obtain ⟨w,u,k⟩ := Set.not_subset.mp j
  obtain ⟨U,V,o,m',f,l',v⟩ := t2_separation (show w ≠ z from k)
  have y' : closure U ⊆ Vᶜ := closure_minimal
    (fun _ h => Set.disjoint_left.mp v h) m'.isClosed_compl
  have t' := (open_hull p q U o).1
  refine Or.inr ⟨closure U,t',?_,?_⟩
  · have h' := p _ (d.2.inter t'.2) ⟨w,u,subset_closure f⟩
    have r' : (D ∩ closure U : Set X) =ᵐ[μ] (A ∩ closure U : Set X) := by
      filter_upwards [e] with x h
      change (x ∈ D) = (x ∈ A) at h
      change (x ∈ D ∧ x ∈ closure U) = (x ∈ A ∧ x ∈ closure U)
      rw [h]
    rwa [← measure_congr r']
  · have h' := p _ (d.2.inter t'.1.isOpen_compl) ⟨z,i,fun h => y' h l'⟩
    have r' : (D \ closure U) =ᵐ[μ] (A \ closure U) := by
      filter_upwards [e] with x h
      change (x ∈ D) = (x ∈ A) at h
      change (x ∈ D ∧ x ∉ closure U) = (x ∈ A ∧ x ∉ closure U)
      rw [h]
    rw [← measure_congr r']
    exact h'

theorem no_atoms : NoAtomsClaim := by
  intro X t m b μ n r A a h
  rcases r.2.2.2 A a h with ⟨x,e⟩|⟨B,u,v,w⟩
  · rw [measure_congr e,measure_singleton] at h
    exact (lt_irrefl _ h).elim
  · have k := u.2.measurableSet.nullMeasurableSet (μ := μ)
    exact ⟨_,_,a.inter k,a.diff k,Set.disjoint_left.mpr (fun _ i j => j.2 i.2),
      Set.inter_union_diff A B,v,w⟩

#print axioms SectorLInfinity.topology
#print axioms SectorLInfinity.no_atoms
end SectorLInfinity
