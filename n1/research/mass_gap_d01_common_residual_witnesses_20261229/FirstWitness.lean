import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
Rows §3, all passages blocked. At fixed path endpoints a rectangle may be
empty. A signed sum can be split into the rectangles with no loss.
-/

namespace Overlap.Residual

variable {C X : Type*} {n : ℕ}

def obstructed (ball : C → X → Prop) (x : Fin n → X) : Prop :=
  ∀ c, ∃ i, ball c (x i)

def firstHit (ball : C → X → Prop) (x : Fin n → X) (a : C → Fin n) : Prop :=
  ∀ c, ball c (x (a c)) ∧ ∀ i, i < a c → ¬ball c (x i)

def rectSlot (ball : C → X → Prop) (a : C → Fin n) (i : Fin n) (p : X) : Prop :=
  ∀ c, (a c = i → ball c p) ∧ (i < a c → ¬ball c p)

theorem first_iff_rect (ball : C → X → Prop) (x : Fin n → X) (a : C → Fin n) :
    firstHit ball x a ↔ ∀ i, rectSlot ball a i (x i) := by
  constructor
  · intro h i c
    exact ⟨fun he => he ▸ (h c).1, (h c).2 i⟩
  · intro h c
    exact ⟨(h (a c) c).1 rfl, fun i => (h i c).2⟩

theorem first_forces_obstruction {ball : C → X → Prop} {x : Fin n → X}
    {a : C → Fin n} (h : firstHit ball x a) : obstructed ball x :=
  fun c => ⟨a c, (h c).1⟩

theorem first_exists {ball : C → X → Prop} {x : Fin n → X} (h : obstructed ball x) :
    ∃ a, firstHit ball x a := by
  classical
  let s (c : C) := Finset.univ.filter (fun i => ball c (x i))
  have nh (c : C) : (s c).Nonempty := by
    obtain ⟨i, hi⟩ := h c
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨fun c => (s c).min' (nh c), fun c => ⟨?_, ?_⟩⟩
  · exact (Finset.mem_filter.mp ((s c).min'_mem (nh c))).2
  · intro i hi hb
    exact (not_le_of_gt hi) (Finset.min'_le _ i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))

theorem first_unique {ball : C → X → Prop} {x : Fin n → X}
    {a b : C → Fin n} (ha : firstHit ball x a) (hb : firstHit ball x b) :
    a = b := by
  funext c
  exact le_antisymm
    (le_of_not_gt fun lt => (ha c).2 (b c) lt (hb c).1)
    (le_of_not_gt fun lt => (hb c).2 (a c) lt (ha c).1)

theorem first_injective {ball : C → X → Prop} {x : Fin n → X}
    {a : C → Fin n} (h : firstHit ball x a)
    (disjoint : ∀ c d p, ball c p → ball d p → c = d) :
    Function.Injective a := by
  intro c d hcd
  exact disjoint c d (x (a d)) (hcd ▸ (h c).1) (h d).1

open scoped Classical in
theorem split_signed [Fintype C] [Fintype X] {V : Type*} [AddCommMonoid V]
    (ball : C → X → Prop) (f : (Fin n → X) → V) :
    (∑ x, if obstructed ball x then f x else 0) =
      ∑ a, ∑ x, if ∀ i, rectSlot ball a i (x i) then f x else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [← first_iff_rect]
  by_cases h : obstructed ball x
  · obtain ⟨a, ha⟩ := first_exists h
    rw [if_pos h, Finset.sum_eq_single a]
    · rw [if_pos ha]
    · exact fun b _ ne => if_neg (fun hb => ne (first_unique hb ha))
    · intro hn
      exact False.elim (hn (Finset.mem_univ _))
  · rw [if_neg h]
    symm
    exact Finset.sum_eq_zero fun _ _ =>
      if_neg (fun hb => h (first_forces_obstruction hb))

#print axioms Overlap.Residual.obstructed
#print axioms Overlap.Residual.firstHit
#print axioms Overlap.Residual.rectSlot
#print axioms Overlap.Residual.first_iff_rect
#print axioms Overlap.Residual.first_forces_obstruction
#print axioms Overlap.Residual.first_exists
#print axioms Overlap.Residual.first_unique
#print axioms Overlap.Residual.first_injective
#print axioms Overlap.Residual.split_signed

end Overlap.Residual
