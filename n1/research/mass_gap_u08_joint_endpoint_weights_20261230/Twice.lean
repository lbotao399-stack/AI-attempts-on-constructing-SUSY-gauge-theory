import Endpoint.Second

/-! A bound for a scalar-subtracted array with two designated free endpoints. -/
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
variable {A t X : ℝ}

theorem extended (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (hb : 0 ≤ B) (q : ℕ → ℝ) (e : ‖Y []‖ ≤ q 0)
    (step : ∀ n : ℕ, 1 ≤ n → B * (q (n+1) + ((n+1:ℕ):ℝ) * q n) ≤ q (n+2))
    (n : ℕ) (l : List α) (hl : l.length = n)
    (ok : admitted (charged w p b B) (fun x y => value w Y [x,y] ≤ q 2) l) (r : ∀ x ∈ l, value w Y [x] ≤ q 1) :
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
    by_cases g : n = 0
    · subst n
      obtain _ | ⟨x,l⟩ := l
      · simp at k
      obtain rfl := List.length_eq_zero_iff.mp (Nat.succ.inj k)
      exact ok.2.1 x (by simp)
    have hx := ok.1 (by omega)
    have hi := ok.2.2
    have hr (x) (w : x ∈ l) := r x (List.mem_cons_of_mem a w)
    refine (recurse hw h hc hx l).trans (le_trans ?_ (step n (by omega)))
    refine mul_le_mul_of_nonneg_left (add_le_add (ih' l k hi hr) ?_) hb
    rw [← k]
    refine remove_bound _ _ _ ?_
    intro u x v t
    subst l
    have hk : (u ++ v).length = n := by
      simp only [List.length_append,List.length_cons] at k ⊢
      omega
    exact ih _ hk (admit_remove u x v hi) (remove_facts u x v hr)

theorem charged_pair (ha : 1 ≤ A) (hs : t ≤ 1)
    (hw : ∀ x i, 0 ≤ w x i) (h : expands b C Y)
    (hc : ∀ x i v, ‖C (x,i) v‖ ≤ p x i * ‖v‖)
    (h₀ : ‖Y []‖ ≤ X) (x y : α)
    (hy : value w Y [y] ≤ A*X) (hx : charged w p b (A*t) x) :
    value w Y [x,y] ≤ secondBound A t X 2 := by
  have a := zero_le_one.trans ha
  have e := (norm_nonneg _).trans h₀
  refine (recurse hw h hc hx [y]).trans ?_
  have u : removeSum [y] (value w Y) ≤ A*X := by
    simpa only [removeSum,add_zero,value,run] using h₀.trans (le_mul_of_one_le_left e ha)
  refine (mul_le_mul (mul_le_of_le_one_right a hs) (add_le_add hy u)
    (by simpa only [removeSum,add_zero,value,run] using
      add_nonneg (value_pos hw Y [y]) (norm_nonneg (Y []))) a).trans_eq ?_
  norm_num [secondBound,Nat.factorial]
  ring

#print axioms Endpoint.extended
#print axioms Endpoint.charged_pair

end Endpoint
end
