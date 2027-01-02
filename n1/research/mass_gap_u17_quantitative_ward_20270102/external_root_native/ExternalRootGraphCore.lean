import ActualOriginalMixedPacking944

namespace Step17Source.Occupied.Marked
variable {V Site : Type} (old : V → Finset Site) (src : Finset Site)

def externalRootSupport : Option V → Finset Site
 | none => src
 | some v => old v

def externalRootGraph := XuGap.mixedPackingGraph944 (externalRootSupport old src)

theorem externalRootOldAdj (v w : V) :
    (externalRootGraph old src).Adj (some v) (some w) ↔
      (XuGap.mixedPackingGraph944 old).Adj v w := by
  simp [externalRootGraph, XuGap.mixedPackingGraph944, externalRootSupport]

theorem externalRootHit (v : V) (x : Site) (hx : x ∈ src) (hy : x ∈ old v) :
    (externalRootGraph old src).Reachable none (some v) := by
  apply SimpleGraph.Adj.reachable
  refine ⟨by simp, ?_⟩
  intro hd
  exact (Finset.disjoint_left.mp hd) hx hy

theorem externalRootOldReachable {v w : V}
    (h : (XuGap.mixedPackingGraph944 old).Reachable v w) :
      (externalRootGraph old src).Reachable (some v) (some w) := by
  obtain ⟨walk⟩ := h
  induction walk with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj tail ih =>
      exact ((externalRootOldAdj old src u v).mpr hadj).reachable.trans ih

theorem externalRootNotJoinedDisjoint (v : V)
    (h : ¬ (externalRootGraph old src).Reachable none (some v)) :
    Disjoint src (old v) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact h (externalRootHit old src v x hx hy)

theorem externalRootCrossDisjoint (v w : V)
    (hv : (externalRootGraph old src).Reachable none (some v))
    (hw : ¬ (externalRootGraph old src).Reachable none (some w)) :
    Disjoint (old v) (old w) := by
  rw [Finset.disjoint_left]
  intro x hx hy
  apply hw
  have hn : v ≠ w := by
    intro heq
    subst w
    exact hw hv
  have ha : (XuGap.mixedPackingGraph944 old).Adj v w :=
    ⟨hn, fun hd => (Finset.disjoint_left.mp hd) hx hy⟩
  exact hv.trans ((externalRootOldAdj old src v w).mpr ha).reachable

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.externalRootOldAdj
#print axioms Step17Source.Occupied.Marked.externalRootOldReachable
#print axioms Step17Source.Occupied.Marked.externalRootHit
#print axioms Step17Source.Occupied.Marked.externalRootNotJoinedDisjoint
#print axioms Step17Source.Occupied.Marked.externalRootCrossDisjoint
