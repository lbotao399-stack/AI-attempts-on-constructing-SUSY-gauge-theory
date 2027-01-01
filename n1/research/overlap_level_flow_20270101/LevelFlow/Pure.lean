import LevelFlow.Fitted

/-! On an exact-weight label the full matrix applied to the constant profile is just the original fit. Zero weight has an empty menu. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
namespace LevelFlow

variable {d : ℕ} (A : Start d)

def topIndex (p : 0 < d) : Index Unit d :=
  ⟨(d,0),p,by simp [order_zero]⟩

theorem top_unique (p : 0 < d) {j : Index Unit d} (e : field j = d) :
    j = topIndex p := by
  have k := bound j
  unfold total at k
  exact same e (vanished (by omega))

theorem below_top (p : 0 < d) (i : Index Unit d) : lower i (topIndex p) := by
  have e : jet (topIndex p) ≤ jet i := fun _ _ => Nat.zero_le _
  have z : order (jet (topIndex p)) = 0 := order_zero
  have q := mass_delta e
  refine ⟨e,?_⟩
  change _ ≤ d
  have b := bound i
  unfold total at b
  omega

theorem top_node (p : 0 < d) (i : Index Unit d) :
    node (below_top p i) = input i := by
  apply same_entry rfl
  change diag (jet i - 0) = jet i ()
  simp [diag]

theorem Start.pure (r : ℂ) {v : Label} (e : WeightTurn.PureWeight d v) :
    A.E r (anchor d v) = asRows d (A.e d v) := by
  funext i
  have p : 0 < d := (pos i).trans_le (small i)
  rw [A.E_at,Finset.sum_eq_single (topIndex p)]
  · rw [A.insert_at r (below_top p i),anchor_at,if_pos (show jet (topIndex p) = 0 from rfl),
      part_at]
    change r ^ order (0 : Powers Unit) • A.e d (WeightTurn.part d v) (node (below_top p i)) = _
    rw [order_zero,pow_zero,one_smul,e]
    apply (Space (LevelFlow.field i)).subtype_injective
    exact congrArg (fun z : Menu true d => (A.e d v z).val) (top_node p i)
  · intro j _ ne
    rw [anchor_single e (fun y => ne (top_unique p y)),map_zero]
  · simp

end LevelFlow

#print axioms LevelFlow.top_unique
#print axioms LevelFlow.below_top
#print axioms LevelFlow.top_node
#print axioms LevelFlow.Start.pure
