import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi

/-!
An ordered pair of trees uses disjoint edge identities. We only require
connectivity, so the bounds also hold for two larger disjoint connected layers.
-/
open Finset

namespace XuGap.Sprint05

variable {V E : Type*} (u v : E → V) (r : V)

def boundary (T : Finset E) (c : V → Bool) : Finset E :=
  T.filter fun e => c (u e) ≠ c (v e)

def Joins (T : Finset E) : Prop :=
  ∀ c : V → Bool, c r = false → (∀ e ∈ T, c (u e) = c (v e)) → ∀ x, c x = false

def critical (T U : Finset E) (a b : V) (c : V → Bool) : Prop :=
  c r = false ∧ c a = c b ∧
  (boundary u v T c).card = 1 ∧ (boundary u v U c).card = 1

variable {u v r} {T U : Finset E} {a b : V}

theorem boundary_injective (h : Joins u v r T) {c d : V → Bool}
    (hc : c r = false) (hd : d r = false)
    (he : boundary u v T c = boundary u v T d) : c = d := by
  have hh : ∀ x, (c x ^^ d x) = false := by
    refine h (fun x => c x ^^ d x) (by simp [hc, hd]) ?_
    intro e hem
    have heq : e ∈ boundary u v T c ↔ e ∈ boundary u v T d := by rw [he]
    simp only [boundary, mem_filter, hem, true_and] at heq
    simp only
    cases h1 : c (u e) <;> cases h2 : c (v e) <;> cases h3 : d (u e) <;>
      cases h4 : d (v e) <;> simp_all
  funext x
  have hx := hh x
  cases hc' : c x <;> cases hd' : d x <;> simp_all

theorem critical_count (h : Joins u v r T) (C : Finset (V → Bool))
    (hC : ∀ c ∈ C, critical u v r T U a b c) : C.card ≤ T.card := by
  classical
  have h1 : ∀ c : C, ∃ e : E, boundary u v T c.val = {e} :=
    fun c => card_eq_one.mp (hC c.val c.property).2.2.1
  choose f hf using h1
  have hfT (c : C) : f c ∈ T := by
    have hm : f c ∈ boundary u v T c.val := by rw [hf]; simp
    exact (mem_filter.mp hm).1
  refine card_le_card_of_injective (f := fun c : C => (⟨f c, hfT c⟩ : T)) ?_
  intro c d he
  have heq : f c = f d := congrArg Subtype.val he
  apply Subtype.ext
  apply boundary_injective h (hC _ c.property).1 (hC _ d.property).1
  rw [hf, hf, heq]

theorem boundary_pos (h : Joins u v r T) {c : V → Bool}
    (hr : c r = false) (hne : ∃ x, c x = true) : 0 < (boundary u v T c).card := by
  obtain ⟨x, hx⟩ := hne
  by_contra! he
  have hem := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
  have hh : ∀ e ∈ T, c (u e) = c (v e) := by
    intro e heT
    by_contra hn
    have hm : e ∈ boundary u v T c := mem_filter.mpr ⟨heT, hn⟩
    rw [hem] at hm
    simp at hm
  have := h c hr hh x
  simp [hx] at this

/-- With even augmented cuts, only the red/blue singleton boundaries
with no external crossing still need a test in the residual matching. -/
theorem exact_cut_test (ht : Joins u v r T) (hu : Joins u v r U) (a b : V)
    (m : (V → Bool) → ℕ)
    (k : (V → Bool) → ℕ)
    (hk : ∀ c, k c = (boundary u v T c).card + (boundary u v U c).card +
      (if c a = c b then 0 else 1) + m c)
    (hp : ∀ c, k c % 2 = 0) :
    (∀ c : V → Bool, c r = false → (∃ x, c x = true) → 4 ≤ k c) ↔
    ∀ c, critical u v r T U a b c → 0 < m c := by
  constructor
  · intro hall c hc
    obtain ⟨hr, he, h1, h2⟩ := hc
    have hn : ∃ x, c x = true := by
      by_contra! h
      have hz : boundary u v T c = ∅ := by
        ext e
        simp [boundary, h]
      rw [hz, card_empty] at h1
      omega
    have hh := hall c hr hn
    rw [hk, h1, h2, if_pos he] at hh
    omega
  · intro hm c hr hn
    have h1 := boundary_pos ht hr hn
    have h2 := boundary_pos hu hr hn
    have he := hk c
    have hpar := hp c
    by_cases hab : c a = c b
    · rw [if_pos hab] at he
      by_contra! hl
      have hh := hm c ⟨hr, hab, by omega, by omega⟩
      omega
    · rw [if_neg hab] at he
      omega

end XuGap.Sprint05

#print axioms XuGap.Sprint05.boundary_injective
#print axioms XuGap.Sprint05.critical_count
#print axioms XuGap.Sprint05.boundary_pos
#print axioms XuGap.Sprint05.exact_cut_test
