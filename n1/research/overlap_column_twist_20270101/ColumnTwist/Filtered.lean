import ColumnTwist.Decrease

/-! The linear start with empty terms omitted preserves the actual filtration. Its difference from the identity lowers doubled weight by six. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable (C : Factor → Factor → ℂ) {d : ℕ} {P : Raw}

theorem reserve (h : P ∈ rawDim d) : start C false P - P ∈ room false d 6 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,t,e,rfl⟩ := hx
    rw [start_word]
    exact room_mono (Nat.add_le_add_right e 6) (drop C l false (Or.inl t))
  | zero => simp
  | add x y _ _ a b =>
    rw [map_add,add_sub_add_comm]
    exact Submodule.add_mem _ a b
  | smul c x _ a =>
    rw [map_smul,← smul_sub]
    exact Submodule.smul_mem _ _ a

theorem lower (h : P ∈ rawDim d) : start C false P - P ∈ rawDim (d-6) := by
  rw [← raw_room]
  apply room_mono (k := 6) (d := d)
  · omega
  · exact reserve C h

theorem preserves (h : P ∈ rawDim d) : start C false P ∈ rawDim d := by
  rw [← sub_add_cancel (start C false P) P,← raw_room]
  exact Submodule.add_mem _ (room_mono (k:=6) (d:=d) (by omega) (reserve C h))
    (by rwa [raw_room])

theorem top (h : P ∈ rawDim d) {m : ℕ} (e : d < m+6) :
    WeightTurn.piece m (start C false P) = WeightTurn.piece m P := by
  rw [← sub_eq_zero,← map_sub]
  have u := reserve C h
  generalize start C false P - P = R at u ⊢
  induction u using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,_,s,rfl⟩ := hx
    rw [WeightTurn.piece_word,if_neg (by omega)]
  | zero => simp
  | add x y _ _ a b => rw [map_add,a,b,add_zero]
  | smul c x _ a => rw [map_smul,a,smul_zero]

end ColumnTwist

#print axioms ColumnTwist.reserve
#print axioms ColumnTwist.lower
#print axioms ColumnTwist.preserves
#print axioms ColumnTwist.top
