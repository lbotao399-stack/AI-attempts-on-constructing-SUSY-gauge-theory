import XuGap.Sprint05Extension
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
Exact normalization of adaptive extraction, and the scalar integral giving
the residual Schur multiplier. The eligible set changes at each step.
-/
open Finset
open scoped Classical

namespace XuGap.Sprint05

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {u v : E → V}
  {F B G : Finset E} {a b : V}

noncomputable def eligible (u v : E → V) (F G : Finset E) : Finset E :=
  (G \ F).filter fun e => ¬ Tied u v F (u e) (v e)

omit [DecidableEq E] in
theorem sparse_subset (h : Sparse u v B) (hs : F ⊆ B) : Sparse u v F := by
  intro A ha
  exact le_trans (Nat.add_le_add_right (card_le_card (filter_subset_filter _ hs)) 2) (h A ha)

theorem eligible_nonempty [Fintype V] (h : Sparse u v F) (hs : F ⊆ G)
    (hp : Primitive u v G a b) (hlt : F.card + 2 < 2 * Fintype.card V) :
    (eligible u v F G).Nonempty := by
  obtain ⟨e, heg, hef, hsp⟩ := extend_primitive h hs hp hlt
  exact ⟨e, mem_filter.mpr ⟨mem_sdiff.mpr ⟨heg, hef⟩, (sparse_insert_iff h hef).mp hsp⟩⟩

noncomputable def mass (u v : E → V) (G : Finset E) : ℕ → Finset E → ℝ
  | 0, _ => 1
  | k+1, F => (∑ e ∈ eligible u v F G, mass u v G k (insert e F)) /
      (eligible u v F G).card

theorem mass_one [Fintype V] (hp : Primitive u v G a b) (k : ℕ) (h : Sparse u v F)
    (hs : F ⊆ G) (hk : F.card + 2 + k ≤ 2 * Fintype.card V) :
    mass u v G k F = 1 := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    have hn := eligible_nonempty h hs hp (by omega)
    have hc : ((eligible u v F G).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_pos.mpr hn).ne'
    have hm : ∀ e ∈ eligible u v F G, mass u v G k (insert e F) = 1 := by
      intro e he
      obtain ⟨hmem, ht⟩ := mem_filter.mp he
      obtain ⟨heg, hef⟩ := mem_sdiff.mp hmem
      exact ih ((sparse_insert_iff h hef).mpr ht) (insert_subset heg hs)
        (by rw [card_insert_of_not_mem hef]; omega)
    rw [mass, sum_congr rfl hm, sum_const, nsmul_eq_mul, mul_one, div_self hc]

theorem eligible_count (hb : Sparse u v B) (hs : F ⊆ B) (hg : B ⊆ G) :
    (eligible u v F G).card = (B \ F).card +
      ((G \ B).filter fun e => ¬ Tied u v F (u e) (v e)).card := by
  let W := (G \ B).filter fun e => ¬ Tied u v F (u e) (v e)
  have hd : Disjoint (B \ F) W := by
    refine disjoint_left.mpr ?_
    intro e he he'
    exact (mem_sdiff.mp (mem_filter.mp he').1).2 (mem_sdiff.mp he).1
  have heq : eligible u v F G = (B \ F) ∪ W := by
    ext e
    constructor
    · intro he
      obtain ⟨hm, ht⟩ := mem_filter.mp he
      obtain ⟨heg, hef⟩ := mem_sdiff.mp hm
      by_cases heb : e ∈ B
      · exact mem_union_left _ (mem_sdiff.mpr ⟨heb, hef⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨heg, heb⟩, ht⟩)
    · intro he
      rcases mem_union.mp he with hbf | hw
      · obtain ⟨heb, hef⟩ := mem_sdiff.mp hbf
        have hi := sparse_subset hb (insert_subset heb hs)
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg heb, hef⟩,
          (sparse_insert_iff (sparse_subset hb hs) hef).mp hi⟩
      · obtain ⟨hm, ht⟩ := mem_filter.mp hw
        obtain ⟨heg, heb⟩ := mem_sdiff.mp hm
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨heg, fun hf => heb (hs hf)⟩, ht⟩
  rw [heq, card_union_of_disjoint hd]

/-- One extraction weight, factored into the density of the future forced
edges and one two-block-value multiplier for every untouched pair. -/
theorem eligible_integral (hb : Sparse u v B) (hs : F ⊆ B) (hg : B ⊆ G)
    (k : ℕ) (hk : (B \ F).card = k+1) :
    (∫ t : ℝ in (0:ℝ)..1, t ^ k *
      ∏ e ∈ G \ B, if Tied u v F (u e) (v e) then 1 else t) =
      1 / ((eligible u v F G).card : ℝ) := by
  let W := (G \ B).filter fun e => ¬ Tied u v F (u e) (v e)
  have heq (t : ℝ) :
      (∏ e ∈ G \ B, if Tied u v F (u e) (v e) then 1 else t) = t ^ W.card := by
    rw [← prod_const]
    unfold W
    rw [prod_filter]
    simp only [ite_not]
  simp_rw [heq, ← pow_add]
  rw [integral_pow, eligible_count hb hs hg, hk]
  simp [W, add_assoc, add_left_comm, add_comm]

theorem extraction_density (k : ℕ) :
    (∫ t : ℝ in (0:ℝ)..1, t ^ k) = 1 / ((k:ℝ)+1) := by
  simp

theorem total_density (k : ℕ) :
    (∏ i ∈ range k, (∫ t : ℝ in (0:ℝ)..1, t ^ i)) =
      1 / (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, extraction_density, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, div_mul_div_comm, one_mul, mul_comm]

end XuGap.Sprint05

#print axioms XuGap.Sprint05.sparse_subset
#print axioms XuGap.Sprint05.eligible_nonempty
#print axioms XuGap.Sprint05.mass_one
#print axioms XuGap.Sprint05.eligible_count
#print axioms XuGap.Sprint05.eligible_integral
#print axioms XuGap.Sprint05.extraction_density
#print axioms XuGap.Sprint05.total_density
