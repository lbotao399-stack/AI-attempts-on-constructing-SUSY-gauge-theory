import XuGap.AlternatingRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# First nonzero degree and the radical of the Majorana form

All statements use the unreduced coefficient. Below the first surviving
degree the contact identity forces every substituted matrix row to vanish.
-/

open Function Equiv
variable {N k : ℕ} [NeZero N] (A : Kernel N)

def Below (A : Kernel N) (k : ℕ) :=
  ∀ l, l < k → ∀ f : Rows N l, orderedWord N l A f = 0

def Survives (A : Kernel N) (k : ℕ) :=
  ∃ f : Rows N k, orderedWord N k A f ≠ 0

theorem first_exists : ∃ k, Below A k ∧ Survives A k := by
  classical
  have ht : ∃ k, Survives A k := by
    refine ⟨N,fun i => basisRow ((1 : SlotPerm N) i),?_⟩
    rw [top_word,orientation_one]
    exact one_ne_zero
  refine ⟨Nat.find ht,?_,Nat.find_spec ht⟩
  intro l hl f
  by_contra h
  exact Nat.find_min ht hl ⟨f,h⟩

theorem surviving_degree (e : Even N) (h : Survives A k) : k ≤ N ∧ Even k := by
  obtain ⟨f,hf⟩ := h
  have hk : k ≤ N ∧ (N-k)%2 = 0 := by
    by_contra he
    exact hf (word_empty_degree _ _ he)
  rw [Nat.even_iff] at e ⊢
  omega

theorem remove_last (s : Skew A) (h : Below A (k+2))
    (f : Rows N (k+2)) (b : Fin N) (e : f (Fin.natAdd k 1) = A b) :
    orderedWord N (k+2) A f = 0 := by
  obtain ⟨g,u,v,rfl⟩ := append_split f
  rw [append_right] at e
  change v = A b at e
  rw [e,ordered_contact_all _ _ s]
  simp [h k (by omega)]

theorem remove_row (s : Skew A) (h : Below A (k+2))
    (f : Rows N (k+2)) (j : Fin (k+2)) (b : Fin N) (e : f j = A b) :
    orderedWord N (k+2) A f = 0 := by
  let a := Fin.natAdd k (1:Fin 2)
  by_cases hj : j = a
  · subst j
    exact remove_last A s h f b e
  have z := remove_last A s h (f ∘ swap j a) b (by
    change f (swap j a a) = _
    rw [swap_apply_right,e])
  have t := (alternatingWord A (k+2)).map_swap f hj
  rw [alternating_apply,alternating_apply,z] at t
  exact neg_eq_zero.mp t.symm

theorem first_update (s : Skew A) (h : Below A k) (e : Even k)
    (f : Rows N k) (j : Fin k) (b : Fin N) :
    orderedWord N k A (update f j (A b)) = 0 := by
  match k with
  | 0 => exact Fin.elim0 j
  | 1 => exact False.elim ((by decide : ¬ Even 1) e)
  | l+2 => exact remove_row A s h _ j b (update_self _ _ _)

#print axioms XuGap.OriginalMeasure.first_exists
#print axioms XuGap.OriginalMeasure.surviving_degree
#print axioms XuGap.OriginalMeasure.remove_last
#print axioms XuGap.OriginalMeasure.remove_row
#print axioms XuGap.OriginalMeasure.first_update

end XuGap.OriginalMeasure
