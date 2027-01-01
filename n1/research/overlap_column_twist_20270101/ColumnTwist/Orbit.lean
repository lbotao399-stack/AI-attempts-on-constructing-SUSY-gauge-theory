import ColumnTwist.EraseSum
import ColumnTwist.Rotate

/-! An adjoint rotation through the complete and the empty-omitting starts. The inductive step works with the combined lower degrees, including a surviving empty suffix. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01
namespace ColumnTwist

variable {C : Factor → Factor → ℂ} (u : SU2) (p : Factor)

theorem rotated_insert (h : Parity C) (b : Invariant C) (l : List Factor) (a : Bool) :
    start C a (LatticeGap.turn u (word (p::l))) =
      LatticeGap.turn u (FreeAlgebra.ι ℂ p) * start C true (LatticeGap.turn u (word l)) -
      start C a (LatticeGap.turn u (partialPair C p (word l))) := by
  rw [word_cons,map_mul,rotated_slot,Finset.sum_mul,map_sum,
    Finset.sum_mul,← rotated_expansion u p b,map_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc,map_smul,insert_linear _ h,smul_sub,smul_mul_assoc,map_smul]

theorem rotated_word (h : Parity C) (b : Invariant C) (l : List Factor) (a : Bool) :
    start C a (LatticeGap.turn u (word l)) = LatticeGap.turn u (start C a (word l)) := by
  induction l,a using expansion.induct with
  | case1 =>
    rw [start_word,word_nil,map_one,← word_nil,start_word,expansion]
    simp
  | case2 a ha =>
    rw [start_word,word_nil,map_one,← word_nil,start_word,expansion]
    simp [ha]
  | case3 q l a ih ih' =>
    rw [rotated_insert u q h b,ih,word_cons,insert_word q h,map_sub,map_mul]
    congr 1
    rw [partial_sum q h,map_sum,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul,ih' j,map_smul,map_smul]

theorem rotated_start (h : Parity C) (b : Invariant C) (P : Raw) (a : Bool) :
    start C a (LatticeGap.turn u P) = LatticeGap.turn u (start C a P) := by
  induction mem_word P using Submodule.span_induction with
  | mem _ hx => obtain ⟨l,rfl⟩ := hx; exact rotated_word u h b _ _
  | zero => simp
  | add x y _ _ v w => rw [map_add,map_add,v,w,map_add,map_add]
  | smul c x _ v => rw [map_smul,map_smul,v,map_smul,map_smul]

end ColumnTwist

#print axioms ColumnTwist.rotated_insert
#print axioms ColumnTwist.rotated_word
#print axioms ColumnTwist.rotated_start
