import LiTopology
import LiBorel

/-!
# The spectrum is extremally disconnected and its point masses are isolated
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

theorem open_in_closed (p : FullSupport μ) {U D : Set X} (u : IsOpen U)
    (d : IsClosed D) (m : μ (U \ D) = 0) : U ⊆ D := by
  intro x h
  by_contra k
  exact (p _ (u.inter d.isOpen_compl) ⟨x,h,k⟩).ne' m

theorem open_hull [BorelSpace X] (p : FullSupport μ)
    (q : ∀ A, NullMeasurableSet A μ → ∃! D : Set X, IsClopen D ∧ D =ᵐ[μ] A)
    (U : Set X) (h : IsOpen U) : IsClopen (closure U) ∧ closure U =ᵐ[μ] U := by
  obtain ⟨D,⟨d,m⟩,_⟩ := q _ h.measurableSet.nullMeasurableSet
  obtain ⟨y,z⟩ := ae_eq_set.mp m
  have a := closure_minimal (open_in_closed p h d.1 z) d.1
  have b : D ⊆ closure U := open_in_closed p d.2 isClosed_closure
    (measure_mono_null (t := D \ U) (fun _ t => ⟨t.1,fun u => t.2 (subset_closure u)⟩) y)
  rw [Set.Subset.antisymm a b]
  exact ⟨d,m⟩

theorem atom [T2Space X] [BorelSpace X] (p : FullSupport μ)
    (q : ∀ A, NullMeasurableSet A μ → ∃! D : Set X, IsClopen D ∧ D =ᵐ[μ] A)
    (x : X) : 0 < μ {x} ↔ IsOpen ({x} : Set X) := by
  refine ⟨fun h => ?_,fun e => p _ e (Set.singleton_nonempty _)⟩
  obtain ⟨D,⟨d,m⟩,_⟩ := q {x} (measurableSet_singleton x).nullMeasurableSet
  have a := open_in_closed p d.2 isClosed_singleton (ae_eq_set.mp m).1
  have n : D.Nonempty := Set.nonempty_iff_ne_empty.mpr fun y => by
    rw [← measure_congr m,y,measure_empty] at h
    exact lt_irrefl _ h
  obtain ⟨y,t⟩ := n
  have j : D = {x} := Set.Subset.antisymm a
    (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp (a t)) ▸ t))
  exact j ▸ d.2

#print axioms SectorLInfinity.open_in_closed
#print axioms SectorLInfinity.open_hull
#print axioms SectorLInfinity.atom
end SectorLInfinity
