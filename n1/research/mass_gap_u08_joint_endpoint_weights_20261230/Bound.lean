import Endpoint.Create
import Endpoint.Order

/-! A two-step induction on the number of independent spectral endpoints. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : α × σ → α × σ → ℂ}
  {Y : List (α × σ) → F} {a : α} {B : ℝ}
variable {C : α × σ → F → F} {p : α → σ → ℝ}

theorem induction_bound (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (hb : 0 ≤ B) (q : ℕ → ℝ) (e : ‖Y []‖ ≤ q 0)
    (step : ∀ n : ℕ, B * (q (n+1) + ((n+1:ℕ):ℝ) * q n) ≤ q (n+2))
    (n : ℕ) (l : List α) (hl : l.length = n)
    (ok : eligible (charged w p b B) l) (r : ∀ x ∈ l, value w Y [x] ≤ q 1) :
    value w Y l ≤ q n := by
  induction n using Nat.twoStepInduction generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact e
  | one =>
    rcases l with _ | ⟨a,l⟩
    · simp at hl
    obtain rfl := List.length_eq_zero_iff.mp (Nat.succ.inj hl)
    exact r a (List.mem_cons_self ..)
  | more n ih ih' =>
    rcases l with _ | ⟨a,l⟩
    · simp at hl
    have k := Nat.succ.inj hl
    have hx := eligible_head ok (by intro u; simp [u] at k)
    have hi := eligible_tail ok
    have hr (x) (w : x ∈ l) := r x (List.mem_cons_of_mem a w)
    refine (recurse hw h hc hx l).trans (le_trans ?_ (step n))
    refine mul_le_mul_of_nonneg_left (add_le_add (ih' l k hi hr) ?_) hb
    rw [← k]
    refine remove_bound _ _ _ ?_
    intro u x v t
    subst l
    have hk : (u ++ v).length = n := by
      simp only [List.length_append,List.length_cons] at k ⊢
      omega
    exact ih _ hk (eligible_remove u x v hi) (remove_facts u x v hr)

theorem scaled_bound (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (hb : 0 ≤ B) (q : ℕ → ℝ) (e : ‖Y []‖ ≤ q 0)
    (step : ∀ n : ℕ, B * (q (n+1) + ((n+1:ℕ):ℝ) * q n) ≤ q (n+2))
    (l : List α) (ok : eligible (charged w p b B) l)
    (r : ∀ x ∈ l, value w Y [x] ≤ q 1) :
    value w Y l ≤ q l.length := induction_bound hw h hc hb q e step _ l rfl ok r

#print axioms Endpoint.induction_bound
#print axioms Endpoint.scaled_bound

end Endpoint
end
