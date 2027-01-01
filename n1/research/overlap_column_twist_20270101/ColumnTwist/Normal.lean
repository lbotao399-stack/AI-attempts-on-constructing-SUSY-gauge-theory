import ColumnTwist.Partner
import ColumnTwist.Braiding
import ColumnTwist.Rotate

/-! A marked contraction commutes with the full Wick start. Keeping the final scalar is essential for this intermediate calculation. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C D : Factor → Factor → ℂ}

theorem start_unit (C : Factor → Factor → ℂ) (a : Bool) :
    start C a 1 = if a then 1 else 0 := by
  rw [← word_nil,start_word,expansion,word_nil]

theorem derivative_start (h : Parity C) (d : Parity D) (p : Factor) (l : List Factor) :
    partialPair C p (start D true (word l)) =
      start D true (partialPair C p (word l)) := by
  induction l using by_partners with
  | z => simp [word_nil,start_unit,derivative_one]
  | s q l ih ih' =>
    have k := pass_cut d ((partialPair C p).comp (start D true))
      ((start D true).comp (partialPair C p)) q l ih'
    simp only [LinearMap.comp_apply] at k
    rw [word_cons,insert_word q d,map_sub,differentiate,ih,k,exchange_partial h d,
      differentiate,map_add,map_smul,map_smul,map_smul,insert_linear q d,smul_sub,add_sub_assoc]

end ColumnTwist

#print axioms ColumnTwist.start_unit
#print axioms ColumnTwist.derivative_start
