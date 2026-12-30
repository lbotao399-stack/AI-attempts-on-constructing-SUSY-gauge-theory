import OriginalActualCanonicalCovariantProduct851

/-! A route comparison records the exact number of adjacent interchanges. Inverse cancellations cost zero even in the interior of a word. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851

def Sorts (p q : List Step) (m : ℕ) : Prop :=
  ∀ r, ∃ t : Chain (p ++ r) (q ++ r), chainSwaps t = m

variable {p q r : List Step} {m n : ℕ}

theorem Sorts.same (p : List Step) : Sorts p p 0 :=
  fun _ => ⟨.nil _, rfl⟩

theorem Sorts.then_do (h : Sorts p q m) (k : Sorts q r n) : Sorts p r (m+n) := by
  intro b
  obtain ⟨t,ht⟩ := h b
  obtain ⟨u,hu⟩ := k b
  exact ⟨chainTrans t u, by rw [chainTrans_swaps,ht,hu]⟩

theorem Sorts.left (h : Sorts p q m) (a : List Step) : Sorts (a ++ p) (a ++ q) m := by
  induction a with
  | nil => exact h
  | cons s a ih =>
    intro b
    obtain ⟨t,ht⟩ := ih b
    exact ⟨prependChain s t, (prependChain_swaps s t).trans ht⟩

theorem Sorts.right (h : Sorts p q m) (a : List Step) : Sorts (p ++ a) (q ++ a) m := by
  intro b
  rw [List.append_assoc, List.append_assoc]
  exact h (a ++ b)

theorem Sorts.block (a b : List Step) :
    Sorts (a ++ b) (b ++ a) (a.length * b.length) := by
  induction b with
  | nil => simpa using Sorts.same a
  | cons s b ih =>
    have h : Sorts (a ++ s::b) (s::(a ++ b)) a.length := by
      intro r
      rw [List.append_assoc a (s::b) r, List.cons_append, List.cons_append, List.append_assoc a b r]
      exact ⟨bubble s a (b ++ r), bubble_swaps s a (b ++ r)⟩
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact h.then_do (ih.left [s])

theorem Sorts.cancel (s : Step) :
    Sorts [s,reverseStep s] [] 0 :=
  fun r => ⟨.cons (.cancel [] r s) (.nil _), rfl⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.Sorts
#print axioms XuGap.GroupedPaths.Sorts.same
#print axioms XuGap.GroupedPaths.Sorts.then_do
#print axioms XuGap.GroupedPaths.Sorts.left
#print axioms XuGap.GroupedPaths.Sorts.right
#print axioms XuGap.GroupedPaths.Sorts.block
#print axioms XuGap.GroupedPaths.Sorts.cancel
