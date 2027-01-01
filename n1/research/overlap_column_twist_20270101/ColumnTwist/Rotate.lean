import ColumnTwist.ColourCut

/-! Joint covariance of the partial contraction and the remaining word for the original adjoint action. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01
namespace ColumnTwist

variable {C : Factor → Factor → ℂ} (u : SU2) (p : Factor)

theorem derivative_one (C : Factor → Factor → ℂ) : partialPair C p 1 = 0 := by
  rw [← word_nil,partial_word,cut]

theorem derivative_rotation (h : Invariant C) (l : List Factor) :
    rotateCut C u p (LatticeGap.turn u (word l)) =
    LatticeGap.turn u (partialPair C p (word l)) := by
  induction l with
  | nil => simp [word_nil,eval_cut,derivative_one]
  | cons q l ih =>
    rw [word_cons,map_mul,joint u p q h,ih,differentiate,map_add,map_smul,map_smul,map_mul]

theorem rotated_expansion (h : Invariant C) (l : List Factor) :
    (∑ i, weight u p i • partialPair C (p.1,i) (LatticeGap.turn u (word l))) =
      LatticeGap.turn u (partialPair C p (word l)) := by
  rw [← eval_cut,derivative_rotation _ _ h]

end ColumnTwist

#print axioms ColumnTwist.derivative_one
#print axioms ColumnTwist.derivative_rotation
#print axioms ColumnTwist.rotated_expansion
