import XuGap.Sprint05PartitionRank

/-!
Red and blue are the allowed colours, so their sets may overlap.
For each pair of partitions, charge an edge at most once.
-/
open scoped Classical
open Finset

namespace XuGap.Sprint05

variable {V E : Type*} [DecidableEq E] (u v : E → V)

noncomputable def available (R B : Finset E) (P Q : Setoid V) : Finset E :=
  R.filter (fun e => ¬ P (u e) (v e)) ∪ B.filter (fun e => ¬ Q (u e) (v e))

variable [Fintype V]

def Feasible (R B : Finset E) : Prop :=
  ∀ P Q : Setoid V, blocks P + blocks Q ≤ (available u v R B P Q).card + 2

variable {u v} {R B : Finset E} {e : E}

theorem feasible_swap (h : Feasible u v R B) : Feasible u v B R := by
  intro P Q
  simpa only [available, union_comm, Nat.add_comm (blocks Q)] using h Q P

theorem erase_witness (h : Feasible u v R B) (heb : e ∈ B)
    (hn : ¬ Feasible u v (R.erase e) B) :
    ∃ P Q : Setoid V, blocks P + blocks Q = (available u v R B P Q).card + 2 ∧
      e ∈ available u v R B P Q ∧ Q (u e) (v e) := by
  unfold Feasible at hn
  push_neg at hn
  obtain ⟨P,Q, hbad⟩ := hn
  have h0 := h P Q
  have hs : (available u v R B P Q).erase e ⊆ available u v (R.erase e) B P Q := by
    intro f hf
    obtain ⟨hne, hm⟩ := mem_erase.mp hf
    rcases mem_union.mp hm with hr | hb
    · obtain ⟨hfr, hp⟩ := mem_filter.mp hr
      exact mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hfr⟩, hp⟩)
    · exact mem_union_right _ hb
  have he : e ∈ available u v R B P Q := by
    by_contra hno
    rw [erase_eq_of_not_mem hno] at hs
    have := card_le_card hs
    omega
  have hc := card_le_card hs
  rw [card_erase_of_mem he] at hc
  refine ⟨P, Q, by omega, he, ?_⟩
  by_contra hq
  have hi : available u v R B P Q ⊆ available u v (R.erase e) B P Q := by
    intro f hf
    by_cases hfe : f = e
    · subst f
      exact mem_union_right _ (mem_filter.mpr ⟨heb, hq⟩)
    · exact hs (mem_erase.mpr ⟨hfe, hf⟩)
  have := card_le_card hi
  omega

theorem choose_colour (h : Feasible u v R B) (her : e ∈ R) (heb : e ∈ B) :
    Feasible u v (R.erase e) B ∨ Feasible u v R (B.erase e) := by
  by_contra! hn
  obtain ⟨P,Q, h1, hmem, hq⟩ := erase_witness h heb hn.1
  have hn' : ¬ Feasible u v (B.erase e) R := fun hh => hn.2 (feasible_swap hh)
  obtain ⟨T,S, h2, hmem', hs⟩ := erase_witness (feasible_swap h) her hn'
  have heq : available u v B R T S = available u v R B S T := union_comm _ _
  rw [heq] at h2 hmem'
  let A := available u v R B P Q
  let C := available u v R B S T
  have hi : available u v R B (P ⊓ S) (Q ⊓ T) ⊆ A ∪ C := by
    intro f hf
    simp only [A, C, available, mem_union, mem_filter, Setoid.inf_iff_and] at hf ⊢
    tauto
  have hj : available u v R B (P ⊔ S) (Q ⊔ T) ⊆ (A ∩ C).erase e := by
    intro f hf
    rcases mem_union.mp hf with hr | hb
    · obtain ⟨hm, hno⟩ := mem_filter.mp hr
      have hp : ¬P (u f) (v f) := fun hh => hno ((show P ≤ P ⊔ S from le_sup_left) hh)
      have ht : ¬S (u f) (v f) := fun hh => hno ((show S ≤ P ⊔ S from le_sup_right) hh)
      exact mem_erase.mpr ⟨fun hfe => ht (hfe.symm ▸ hs),
        mem_inter.mpr ⟨mem_union_left _ (mem_filter.mpr ⟨hm, hp⟩),
          mem_union_left _ (mem_filter.mpr ⟨hm, ht⟩)⟩⟩
    · obtain ⟨hm, hno⟩ := mem_filter.mp hb
      have hp : ¬Q (u f) (v f) := fun hh => hno ((show Q ≤ Q ⊔ T from le_sup_left) hh)
      have ht : ¬T (u f) (v f) := fun hh => hno ((show T ≤ Q ⊔ T from le_sup_right) hh)
      exact mem_erase.mpr ⟨fun hfe => hp (hfe.symm ▸ hq),
        mem_inter.mpr ⟨mem_union_right _ (mem_filter.mpr ⟨hm, hp⟩),
          mem_union_right _ (mem_filter.mpr ⟨hm, ht⟩)⟩⟩
  have hem : e ∈ A ∩ C := mem_inter.mpr ⟨hmem, hmem'⟩
  have h3 := card_le_card hi
  have h4 := card_le_card hj
  rw [card_erase_of_mem hem] at h4
  have h5 := card_pos.mpr ⟨e, hem⟩
  have h6 := card_union_add_card_inter A C
  have h7 := blocks_uncross P S
  have h8 := blocks_uncross Q T
  have h9 := h (P ⊓ S) (Q ⊓ T)
  have h10 := h (P ⊔ S) (Q ⊔ T)
  change _ = A.card + 2 at h1
  change _ = C.card + 2 at h2
  omega

theorem disjoint_colours {R B : Finset E} (h : Feasible u v R B) :
    ∃ T U : Finset E, T ⊆ R ∧ U ⊆ B ∧ Disjoint T U ∧ Feasible u v T U := by
  by_cases hh : Disjoint R B
  · exact ⟨R, B, Subset.rfl, Subset.rfl, hh, h⟩
  obtain ⟨e, hr, hb⟩ := not_disjoint_iff.mp hh
  rcases choose_colour h hr hb with h' | h'
  · obtain ⟨T,U,ht,hu,hd,hf⟩ := disjoint_colours h'
    exact ⟨T,U, ht.trans (erase_subset _ _), hu, hd, hf⟩
  · obtain ⟨T,U,ht,hu,hd,hf⟩ := disjoint_colours h'
    exact ⟨T,U, ht, hu.trans (erase_subset _ _), hd, hf⟩
termination_by R.card + B.card
decreasing_by
  · have := card_pos.mpr ⟨_, hr⟩
    rw [card_erase_of_mem hr]
    omega
  · have := card_pos.mpr ⟨_, hb⟩
    rw [card_erase_of_mem hb]
    omega

end XuGap.Sprint05

#print axioms XuGap.Sprint05.feasible_swap
#print axioms XuGap.Sprint05.erase_witness
#print axioms XuGap.Sprint05.choose_colour
#print axioms XuGap.Sprint05.disjoint_colours
