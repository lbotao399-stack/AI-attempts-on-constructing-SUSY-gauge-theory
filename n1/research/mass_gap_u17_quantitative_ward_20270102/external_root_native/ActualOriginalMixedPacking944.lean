import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic

/-! Expansion Lemma 2 actual K' packing: each member is an actual
exceptional entry or clump with its original support. Splitting into
connected components and rejoining disjoint connected blocks are
inverse, independently of the ordering of even entries. The
coefficient and flag multiplication are not modified by this step. -/
namespace XuGap
variable {V Site Block : Type}

def mixedPackingGraph944 (s : V → Finset Site) : SimpleGraph V where
  Adj i j := i≠j ∧ ¬Disjoint (s i) (s j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hd => h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def mixedPackingBlock944 (s : V → Finset Site) (p : V→Block) (b:Block) :
    Set Site := {x | ∃ i, p i=b ∧ x∈s i}

/-- The complete actual graph components give disjoint merged
supports; no formerly excluded site is removed. -/
theorem mixedActualComponentsDisjoint944 (s : V → Finset Site)
    (p : V→Block)
    (hp:∀ i j, p i=p j ↔ (mixedPackingGraph944 s).Reachable i j)
    {a b:Block} (h:a≠b) :
    Disjoint (mixedPackingBlock944 s p a) (mixedPackingBlock944 s p b) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i,hi,hxi⟩ := hx
  obtain ⟨j,hj,hxj⟩ := hy
  have hneq:i≠j:=by
    intro heq
    subst j
    exact h (hi.symm.trans hj)
  have hAdj:(mixedPackingGraph944 s).Adj i j :=
    ⟨hneq, fun hd => (Finset.disjoint_left.mp hd) hxi hxj⟩
  have hij: p i=p j := (hp i j).mpr hAdj.reachable
  exact h (hi.symm.trans (hij.trans hj))

/-- Conversely, any partition into connected members whose merged
supports are disjoint must partition by actual reachability,
with no other possible relabeling of connectivity. -/
theorem mixedPackingPartitionUnique944 (s : V → Finset Site)
    (p : V→Block)
    (hConn:∀ i j, p i=p j → (mixedPackingGraph944 s).Reachable i j)
    (hDisj:∀ a b, a≠b → Disjoint (mixedPackingBlock944 s p a) (mixedPackingBlock944 s p b)) :
    ∀ i j, p i=p j ↔ (mixedPackingGraph944 s).Reachable i j := by
  classical
  intro i j
  constructor
  · exact hConn i j
  · intro h
    obtain ⟨w⟩:=h
    induction w with
    | nil => rfl
    | @cons u v w huv walk ih =>
      have hab:p u=p v:=by
        by_contra hn
        apply huv.2
        rw [Finset.disjoint_left]
        intro x hxu hxv
        exact (Set.disjoint_left.mp (hDisj (p u) (p v) hn))
          (show x∈mixedPackingBlock944 s p (p u) from ⟨u,rfl,hxu⟩)
          (show x∈mixedPackingBlock944 s p (p v) from ⟨v,rfl,hxv⟩)
      exact hab.trans ih

#print axioms mixedActualComponentsDisjoint944
#print axioms mixedPackingPartitionUnique944
end XuGap
