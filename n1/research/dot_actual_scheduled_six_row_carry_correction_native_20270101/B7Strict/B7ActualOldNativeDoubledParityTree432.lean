import B7ActualOldNativeDoubledParityReplicaCount432
import B7ActualOldNativePhysicalEdgePartition432

/-! Actual proof-gauge parity forest: one positive internal predecessor
edge for every non-odd node, all second halves δ included. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]

local instance (z:Site (2*n))(a:Fin 4):Decidable (isOdd z a):=by unfold isOdd; infer_instance

def Missing (z:Site (2*n)) : Finset (Fin 4) :=
  Finset.univ.filter (fun a=>¬isOdd z a)
def rawTree (e:Link (2*n)) : Prop :=
  ¬isOdd e.1 e.2 ∧ ∀b:Fin 4,b<e.2→isOdd e.1 b

theorem rawTree_internal (e:Link (2*n))(h:rawTree e):
    parent (advance e.1 e.2)=parent e.1:=parent_advance_even e.1 e.2 h.1

theorem rawTree_rank (e:Link (2*n))(h:rawTree e):
    Missing (advance e.1 e.2)=(Missing e.1).erase e.2 := by
  classical
  ext a
  simp only [Missing,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
  by_cases ha:a=e.2
  · subst a
    simp [advance_odd_self,h.1]
  · simp [ha,advance_odd_other e.1 e.2 a (Ne.symm ha)]

theorem rawTree_strict (e:Link (2*n))(h:rawTree e):
    (Missing (advance e.1 e.2)).card<(Missing e.1).card:=by
  rw [rawTree_rank _ h]
  exact Finset.card_erase_lt_of_mem (by simpa [Missing] using h.1)

theorem delta_is_tree (e:Link n) : rawTree (delta e) := by
  rcases e with ⟨x,a⟩
  constructor
  · change ¬isOdd (advance (siteNode x) a) a
    intro h
    exact (advance_odd_self _ _).mp h (node_odd x a)
  · intro b hb
    change b<a at hb
    change isOdd (advance (siteNode x) a) b
    rw [advance_odd_other _ _ _ (Ne.symm (ne_of_lt hb))]
    exact node_odd x b

theorem alpha_not_tree (e:Link n) : ¬rawTree (alpha e) := by
  intro h
  exact h.1 (node_odd e.1 e.2)

theorem rawTree_exists_unique (z:Site (2*n))(hz:(Missing z).Nonempty):
    ∃!a:Fin 4,rawTree (z,a) := by
  classical
  let a:Fin 4:=(Missing z).min' hz
  have hmem:a∈Missing z:=Finset.min'_mem _ _
  have ho:¬isOdd z a:=by simpa [Missing] using hmem
  refine ⟨a,⟨ho,?_⟩,?_⟩
  · intro b hb
    by_contra h
    exact (not_le_of_gt hb) (Finset.min'_le _ b (by simpa [Missing] using h))
  · intro b hb
    have hbmem:b∈Missing z:=by simpa [Missing] using hb.1
    have hle:a≤b:=Finset.min'_le _ _ hbmem
    apply le_antisymm ?_ hle
    by_contra h
    exact ho (hb.2 a (lt_of_not_ge h))

theorem missing_empty_node (z:Site (2*n)) (h:Missing z=∅):
    z=siteNode (parent z):=by
  have ho:∀a,isOdd z a:=by
    intro a
    by_contra hn
    have hm:a∈Missing z:=by simpa [Missing] using hn
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  calc
    z=cellSite (parent z) (parityAt z):=(cellSite_parent_parity z).symm
    _=siteNode (parent z):=by
      have h1:∀a,parityAt z a=1:=by intro a; exact Fin.ext (ho a)
      rcases hp:parent z with ⟨x0,x1,x2,x3⟩
      simp [h1,cellSite,siteNode,liftCoord,oddNode]

end B7ActualOldNativeDoubledNode
