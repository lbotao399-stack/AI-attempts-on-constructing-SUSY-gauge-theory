import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
An edge is a slot pair with a distinct identity, including parallel pairs.
The tight-block relation depends only on the pairs extracted so far.
-/

open Finset

namespace XuGap.Sprint05

variable {V E : Type*} [DecidableEq V] (u v : E → V)

def inside (F : Finset E) (A : Finset V) : Finset E :=
  F.filter fun e => u e ∈ A ∧ v e ∈ A

def Sparse (F : Finset E) : Prop :=
  ∀ A : Finset V, A.Nonempty → (inside u v F A).card + 2 ≤ 2 * A.card

def Tight (F : Finset E) (A : Finset V) : Prop :=
  A.Nonempty ∧ (inside u v F A).card + 2 = 2 * A.card

def Tied (F : Finset E) (x y : V) : Prop :=
  ∃ A : Finset V, Tight u v F A ∧ x ∈ A ∧ y ∈ A

variable {u v} {F : Finset E} {A B : Finset V}

theorem tight_singleton (h : Sparse u v F) (x : V) : Tight u v F {x} := by
  have ht := h {x} (singleton_nonempty x)
  refine ⟨singleton_nonempty x, ?_⟩
  rw [card_singleton] at ht ⊢
  omega

theorem tight_union (h : Sparse u v F) (ha : Tight u v F A) (hb : Tight u v F B)
    (hi : (A ∩ B).Nonempty) : Tight u v F (A ∪ B) := by
  classical
  have hsub : inside u v F A ∪ inside u v F B ⊆ inside u v F (A ∪ B) := by
    intro e he
    simp only [inside, mem_union, mem_filter] at he ⊢
    rcases he with ⟨he, hx, hy⟩ | ⟨he, hx, hy⟩
    · exact ⟨he, Or.inl hx, Or.inl hy⟩
    · exact ⟨he, Or.inr hx, Or.inr hy⟩
  have heq : inside u v F A ∩ inside u v F B = inside u v F (A ∩ B) := by
    ext e
    simp only [inside, mem_inter, mem_filter]
    tauto
  have hne : (A ∪ B).Nonempty := ha.1.mono subset_union_left
  refine ⟨hne, ?_⟩
  have h1 := card_union_add_card_inter (inside u v F A) (inside u v F B)
  rw [heq] at h1
  have h2 := card_union_add_card_inter A B
  have h3 := card_le_card hsub
  have h4 := h _ hi
  have h5 := h _ hne
  have h6 := ha.2
  have h7 := hb.2
  omega

theorem tied_equivalence (h : Sparse u v F) : Equivalence (Tied u v F) where
  refl x := ⟨{x}, tight_singleton h x, mem_singleton_self x, mem_singleton_self x⟩
  symm := by
    rintro _ _ ⟨A, ha, hx, hy⟩
    exact ⟨A, ha, hy, hx⟩
  trans := by
    rintro _ y _ ⟨A, ha, hx, hy⟩ ⟨B, hb, hy', hz⟩
    exact ⟨A ∪ B, tight_union h ha hb ⟨y, mem_inter.mpr ⟨hy, hy'⟩⟩,
      mem_union_left _ hx, mem_union_right _ hz⟩

theorem tied_mono {G : Finset E} (h : Sparse u v G) (hs : F ⊆ G)
    {x y : V} (ht : Tied u v F x y) : Tied u v G x y := by
  obtain ⟨A, ⟨hne, heq⟩, hx, hy⟩ := ht
  refine ⟨A, ⟨hne, ?_⟩, hx, hy⟩
  have hp := h A hne
  have hl : (inside u v F A).card ≤ (inside u v G A).card :=
    card_le_card (filter_subset_filter _ hs)
  omega

theorem sparse_insert_iff [DecidableEq E] (h : Sparse u v F) {e : E} (he : e ∉ F) :
    Sparse u v (insert e F) ↔ ¬Tied u v F (u e) (v e) := by
  have he' (S : Finset V) : e ∉ inside u v F S :=
    fun hmem => he (mem_filter.mp hmem).1
  constructor
  · rintro hi ⟨S, ⟨hne, hcard⟩, hx, hy⟩
    have ht := hi S hne
    have hm : inside u v (insert e F) S = insert e (inside u v F S) := by
      simp [inside, filter_insert, hx, hy]
    rw [hm, card_insert_of_not_mem (he' S)] at ht
    omega
  · intro hn S hne
    have ht := h S hne
    by_cases hc : u e ∈ S ∧ v e ∈ S
    · have hlt : (inside u v F S).card + 2 ≠ 2 * S.card :=
        fun heq => hn ⟨S, ⟨hne, heq⟩, hc⟩
      have hm : inside u v (insert e F) S = insert e (inside u v F S) := by
        simp [inside, filter_insert, hc.1, hc.2]
      rw [hm, card_insert_of_not_mem (he' S)]
      omega
    · simpa only [inside, filter_insert, if_neg hc] using ht

/-- Finite tight classes themselves attain the sparsity bound. -/
theorem exists_tight_class [Fintype V] (h : Sparse u v F) (x : V) :
    ∃ S : Finset V, Tight u v F S ∧ ∀ y, y ∈ S ↔ Tied u v F x y := by
  classical
  let t := (univ : Finset (Finset V)).filter fun A => Tight u v F A ∧ x ∈ A
  have hs : {x} ∈ t := mem_filter.mpr
    ⟨mem_univ _, tight_singleton h x, mem_singleton_self _⟩
  obtain ⟨S, hS, hm⟩ := exists_max_image t card ⟨_, hs⟩
  obtain ⟨ht, hx⟩ := (mem_filter.mp hS).2
  refine ⟨S, ht, fun y => ⟨fun hy => ⟨S, ht, hx, hy⟩, ?_⟩⟩
  rintro ⟨A, ha, hx', hy⟩
  have hu : S ∪ A ∈ t := mem_filter.mpr
    ⟨mem_univ _, tight_union h ht ha ⟨x, mem_inter.mpr ⟨hx, hx'⟩⟩, mem_union_left _ hx⟩
  have heq : S = S ∪ A := eq_of_subset_of_card_le subset_union_left (hm _ hu)
  rw [heq]
  exact mem_union_right _ hy

end XuGap.Sprint05

#print axioms XuGap.Sprint05.tight_singleton
#print axioms XuGap.Sprint05.tight_union
#print axioms XuGap.Sprint05.tied_equivalence
#print axioms XuGap.Sprint05.tied_mono
#print axioms XuGap.Sprint05.sparse_insert_iff
#print axioms XuGap.Sprint05.exists_tight_class
