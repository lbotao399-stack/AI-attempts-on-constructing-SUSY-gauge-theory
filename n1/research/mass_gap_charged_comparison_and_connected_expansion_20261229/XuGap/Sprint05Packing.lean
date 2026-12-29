import XuGap.Sprint05TwoColours
import XuGap.Sprint05ResidualCuts
import XuGap.Sprint05Extension

/-! Full sparse sets split into two disjoint trees on the given vertex type. -/
open Finset
open scoped Classical

namespace XuGap.Sprint05

variable {V E : Type*} [Fintype V] [DecidableEq E]
  {u v : E → V} {F G T U : Finset E}

theorem layer_bounds (h : Feasible u v T U) (r : V) :
    Fintype.card V ≤ T.card + 1 ∧ Joins u v r T := by
  have h0 := blocks_pos (⊤ : Setoid V) r
  have h1 := h ⊥ ⊤
  rw [blocks_discrete] at h1
  have hs : available u v T U ⊥ ⊤ ⊆ T := by
    intro e he
    rcases mem_union.mp he with ht | hu
    · exact (mem_filter.mp ht).1
    · exact ((mem_filter.mp hu).2 trivial).elim
  have h2 := card_le_card hs
  refine ⟨by omega, ?_⟩
  intro c hr hc x
  have h3 := h (Setoid.ker c) ⊤
  have hem : available u v T U (Setoid.ker c) ⊤ = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro e he
    rcases mem_union.mp he with ht | hu
    · exact (mem_filter.mp ht).2 (hc _ (mem_filter.mp ht).1)
    · exact (mem_filter.mp hu).2 trivial
  rw [hem, card_empty] at h3
  have heq : c x = c r := blocks_one_rel (Setoid.ker c) (by omega) x r
  exact heq.trans hr

variable [DecidableEq V]

theorem full_sparse_feasible (h : Sparse u v F)
    (he : F.card + 2 = 2 * Fintype.card V) : Feasible u v F F := by
  intro P Q
  let D := P ⊓ Q
  let q := Quotient.mk D
  let A := fun z : Quotient D => univ.filter fun x => q x = z
  have hA (z : Quotient D) : (A z).Nonempty := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hV : (∑ z, (A z).card) = Fintype.card V := by
    simp only [A, card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    simp
  let J := F.filter (fun e => q (u e) = q (v e))
  have hE : (∑ z, (inside u v F (A z)).card) = J.card := by
    simp only [inside, A, J, card_eq_sum_ones, mem_filter, mem_univ, true_and, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    by_cases hc : q (u e) = q (v e)
    · simp [hc]
    · have hn (z : Quotient D) : ¬(q (u e) = z ∧ q (v e) = z) :=
        fun hz => hc (hz.1.trans hz.2.symm)
      simp [hn, hc]
  have hsum := sum_le_sum (s := univ) fun z _ => h (A z) (hA z)
  rw [sum_add_distrib, hE, sum_const, card_univ, smul_eq_mul, ← mul_sum, hV] at hsum
  have heq : available u v F F P Q = F \ J := by
    ext e
    simp only [available, mem_union, mem_filter, J, mem_sdiff, q, Quotient.eq,
      D]
    change _ ↔ e ∈ F ∧ ¬(e ∈ F ∧ P (u e) (v e) ∧ Q (u e) (v e))
    tauto
  rw [heq]
  have hc := card_sdiff_add_card_eq_card (show J ⊆ F from filter_subset _ _)
  have h1 : blocks P ≤ blocks D := blocks_refine inf_le_left
  have h2 : blocks Q ≤ blocks D := blocks_refine inf_le_right
  unfold blocks at h1 h2 ⊢
  omega

theorem pack_tight (r : V) (h : Sparse u v F)
    (he : F.card + 2 = 2 * Fintype.card V) :
    ∃ T U : Finset E, T ∪ U = F ∧ Disjoint T U ∧ Joins u v r T ∧ Joins u v r U ∧
      T.card + 1 = Fintype.card V ∧ U.card + 1 = Fintype.card V := by
  obtain ⟨T,U,ht,hu,hd,hf⟩ := disjoint_colours (full_sparse_feasible h he)
  obtain ⟨hc, hj⟩ := layer_bounds hf r
  obtain ⟨hc', hj'⟩ := layer_bounds (feasible_swap hf) r
  have hs := union_subset ht hu
  have hbound := card_le_card hs
  rw [card_union_of_disjoint hd] at hbound
  refine ⟨T,U,eq_of_subset_of_card_le hs ?_,hd,hj,hj',by omega,by omega⟩
  rw [card_union_of_disjoint hd]
  omega

theorem primitive_two_trees {a b : V} (hp : Primitive u v G a b) :
    ∃ T U : Finset E, T ∪ U ⊆ G ∧ Disjoint T U ∧ Joins u v a T ∧ Joins u v a U ∧
      T.card + 1 = Fintype.card V ∧ U.card + 1 = Fintype.card V := by
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨a⟩)
  have h : Sparse u v ∅ := by
    intro A ha
    have := card_pos.mpr ha
    simp only [inside, filter_empty, card_empty]
    omega
  obtain ⟨B, _, hs, hb, he⟩ := complete_primitive h (empty_subset G) hp
    (2 * Fintype.card V - 2) (by rw [card_empty]; omega)
  rw [card_empty] at he
  obtain ⟨T,U,heq,hd,hj,hj',ht,hu⟩ := pack_tight a hb (by omega)
  exact ⟨T,U, heq.symm ▸ hs,hd,hj,hj',ht,hu⟩

end XuGap.Sprint05

#print axioms XuGap.Sprint05.layer_bounds
#print axioms XuGap.Sprint05.full_sparse_feasible
#print axioms XuGap.Sprint05.pack_tight
#print axioms XuGap.Sprint05.primitive_two_trees
