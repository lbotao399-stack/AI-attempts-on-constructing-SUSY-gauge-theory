import MassLift.Distances
import MassLift.Regions
import LatticeGap.Xi.Nodes

/-! Identify the two support predicates, including windings and equal-time separations. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap
open XuGap.CommonOS
open LatticeGap.Xi (Auxiliary SepA SepP tests IterLim corrA)
variable {P : Programme} {X : Auxiliary P} {k : ℕ}

theorem shrink_region {U : Set Point} {R : Set (Point × Point)} {K : Region k}
    (h : GoodRegion U R K) {f : Tests k} (hf : XuGap.CommonOS.Fits K f) :
    GoodRegion U R (supported f) :=
  ⟨fun j => (h.1 j).of_isClosed_subset isClosed_closure (hf j),
    fun j => (hf j).trans (h.2.1 j),
    fun i j hij _ hxy => h.2.2 i j hij ⟨hf i hxy.1, hf j hxy.2⟩⟩

theorem ordinary_disjoint {K : Region k}
    (h : GoodRegion Set.univ ordinaryRelation K) :
    ∀ i j, i < j → Disjoint (K i) (K j) := by
  intro i j hij
  exact Set.disjoint_left.2 fun x hx hy => h.2.2 i j hij
    (show (x,x) ∈ K i ×ˢ K j from ⟨hx,hy⟩) rfl

theorem ordinary_region (f : Tests k) :
    SepA (List.ofFn f) ↔ GoodRegion Set.univ ordinaryRelation (supported f) := by
  unfold SepA
  rw [List.pairwise_ofFn]
  constructor
  · rintro ⟨hc,h⟩
    refine ⟨fun i => hc _ ((List.mem_ofFn' _ _).2 ⟨i,rfl⟩),
      fun _ => Set.subset_univ _, ?_⟩
    rintro i j hij ⟨x,y⟩ ⟨hx,hy⟩
    change x ≠ y
    rintro rfl
    exact Set.disjoint_left.1 (@h i j hij) hx hy
  · intro h
    refine ⟨?_,ordinary_disjoint h⟩
    intro g hg
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 hg
    exact h.1 i

theorem torus_region {d : ℝ} (hd : 0 < d) (f : Tests k) :
    SepP d (List.ofFn f) ↔ GoodRegion (window d) (torusRelation d) (supported f) := by
  unfold SepP
  rw [List.pairwise_ofFn]
  constructor
  · rintro ⟨hc,h⟩
    have h' : ∀ i, HasCompactSupport (f i) ∧ tsupport (f i) ⊆ window d :=
      fun i => hc _ ((List.mem_ofFn' _ _).2 ⟨i,rfl⟩)
    refine ⟨fun i => (h' i).1, fun i => (h' i).2, ?_⟩
    rintro i j hij ⟨x,y⟩ ⟨hx,hy⟩
    exact (finite_shifts hd ((h' i).2 hx) ((h' j).2 hy)).2 (@h i j hij x hx y hy)
  · intro h
    constructor
    · intro g hg
      obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 hg
      exact ⟨h.1 i,h.2.1 i⟩
    · intro i j hij x hx y hy
      exact (finite_shifts hd (h.2.1 i hx) (h.2.1 j hy)).1
        (h.2.2 i j hij ⟨hx,hy⟩)

#print axioms MassLift.shrink_region
#print axioms MassLift.ordinary_disjoint
#print axioms MassLift.ordinary_region
#print axioms MassLift.torus_region

end MassLift
end
