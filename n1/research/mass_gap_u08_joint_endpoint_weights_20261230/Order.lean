import Endpoint.Lift

/-! An unrestricted position may be placed last by graded exchange. Subwords inherit the condition. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α : Type} {P : α → Prop} {a : α} {l : List α}

def eligible (P : α → Prop) : List α → Prop
  | [] => True
  | x::r => (r ≠ [] → P x) ∧ eligible P r

theorem eligible_tail (h : eligible P (a::l)) : eligible P l := h.2

theorem eligible_head (h : eligible P (a::l)) (k : l ≠ []) : P a := h.1 k

theorem eligible_remove (u : List α) (x : α) (v : List α)
    (h : eligible P (u ++ x::v)) : eligible P (u ++ v) := by
  induction u with
  | nil => exact h.2
  | cons b u ih =>
    refine ⟨?_,ih h.2⟩
    intro _
    exact h.1 (by simp)

theorem eligible_all (h : ∀ i ∈ l, P i) : eligible P l := by
  induction l with
  | nil => trivial
  | cons b l ih =>
    exact ⟨fun _ => h b (List.mem_cons_self ..), ih (fun i e => h i (List.mem_cons_of_mem b e))⟩

theorem eligible_last (h : ∀ i ∈ l, P i) (x : α) : eligible P (l ++ [x]) := by
  induction l with
  | nil => exact ⟨fun f => (f rfl).elim,True.intro⟩
  | cons b l ih =>
    exact ⟨fun _ => h b (List.mem_cons_self ..), ih (fun i e => h i (List.mem_cons_of_mem b e))⟩

theorem remove_facts {Q : α → Prop} (u : List α) (x : α) (v : List α)
    (h : ∀ i ∈ u ++ x::v, Q i) : ∀ i ∈ u ++ v, Q i := by
  intro i hi
  apply h i
  simp only [List.mem_append,List.mem_cons]
  exact (List.mem_append.mp hi).imp_right Or.inr

#print axioms Endpoint.eligible
#print axioms Endpoint.eligible_tail
#print axioms Endpoint.eligible_head
#print axioms Endpoint.eligible_remove
#print axioms Endpoint.eligible_all
#print axioms Endpoint.eligible_last
#print axioms Endpoint.remove_facts

end Endpoint
end
