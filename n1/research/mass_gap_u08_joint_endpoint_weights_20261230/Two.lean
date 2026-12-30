import Endpoint.Order

/-! All but two labels pay the column bound. Every ordered subpair inherits its own terminal estimate. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α : Type} {P : α → Prop} {Q : α → α → Prop} {a : α} {l : List α}

def admitted (P : α → Prop) (Q : α → α → Prop) : List α → Prop
  | [] => True
  | x::r => (2 ≤ r.length → P x) ∧ (∀ y ∈ r, Q x y) ∧ admitted P Q r

theorem admit_remove (u : List α) (x : α) (v : List α)
    (h : admitted P Q (u ++ x::v)) : admitted P Q (u ++ v) := by
  induction u with
  | nil => exact h.2.2
  | cons b u ih =>
    refine ⟨?_,remove_facts u x v h.2.1,ih h.2.2⟩
    intro e
    apply h.1
    change 2 ≤ (u ++ v).length at e
    change 2 ≤ (u ++ x::v).length
    simp only [List.length_append,List.length_cons] at e ⊢
    omega

theorem admit_last (x y : α) (h : ∀ a ∈ l, P a) (he : Q x y)
    (q : ∀ a ∈ l, ∀ b ∈ l ++ [x,y], Q a b) : admitted P Q (l ++ [x,y]) := by
  induction l with
  | nil =>
    refine ⟨fun u => by simp at u,?_,fun u => by simp at u,by simp,True.intro⟩
    simpa using he
  | cons a l ih =>
    exact ⟨fun _ => h a (by simp),fun z hz => q a (by simp) z (List.mem_cons_of_mem _ hz),
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
        (fun c hc z hz => q c (List.mem_cons_of_mem _ hc) z (List.mem_cons_of_mem _ hz))⟩

#print axioms Endpoint.admitted
#print axioms Endpoint.admit_remove
#print axioms Endpoint.admit_last

end Endpoint
end
