import WeightTurn.Block

/-! All sums over doubled dimensions below are finite on the specified input polynomial. There is no choice of a maximal word length over the family. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

theorem finite_weights (P : Raw) : ∃ s : Finset ℕ,
    ∀ l, wordWeight l ∉ s → coeffL l P = 0 := by
  induction mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    refine ⟨{wordWeight w},fun l hl => ?_⟩
    have e : w ≠ l := by rintro rfl; exact hl (Finset.mem_singleton_self _)
    exact (coeff_word l w).trans (if_neg e)
  | zero => exact ⟨∅,fun _ _ => map_zero _⟩
  | add _ _ _ _ a b =>
    obtain ⟨s,a⟩ := a
    obtain ⟨t,b⟩ := b
    refine ⟨s ∪ t,fun l h => ?_⟩
    simp only [Finset.mem_union,not_or] at h
    rw [map_add,a _ h.1,b _ h.2,add_zero]
  | smul c _ _ h =>
    obtain ⟨s,a⟩ := h
    exact ⟨s,fun l h => by rw [map_smul,a _ h,smul_zero]⟩

theorem cut_dim {n : ℕ} {P : Raw} (hp : P ∈ rawDim n) (m : ℕ) :
    piece m P ∈ rawDim m := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,h,_,rfl⟩ := hx
    rw [piece_word]
    split
    · next e => exact Submodule.subset_span ⟨w,h,e.le,rfl⟩
    · exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem above {m n : ℕ} {P : Raw} (hp : P ∈ rawDim n) (h : n < m) :
    piece m P = 0 := by
  induction hp using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨w,_,a,rfl⟩ := hx
    rw [piece_word,if_neg (ne_of_lt (lt_of_le_of_lt a h))]
  | zero => rw [map_zero]
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | smul c _ _ a => rw [map_smul,a,smul_zero]

theorem recover {n : ℕ} {P : Raw} (hp : P ∈ rawDim n) :
    ∑ m ∈ Finset.range (n+1), piece m P = P := by
  induction hp using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨w,_,a,rfl⟩ := hx
    simp only [piece_word,Finset.sum_ite_eq,Finset.mem_range,if_pos (Nat.lt_succ_of_le a)]
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add,Finset.sum_add_distrib,a,b]
  | smul c _ _ a => simp only [map_smul,← Finset.smul_sum,a]

end WeightTurn

#print axioms WeightTurn.finite_weights
#print axioms WeightTurn.cut_dim
#print axioms WeightTurn.above
#print axioms WeightTurn.recover
