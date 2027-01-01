import ColumnTwist.EraseSum
import ColumnTwist.Normal

/-! A fourth-order test at physical dimension six. The first and third factors may agree. The crossing term goes through one preceding odd slot. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C : Factor → Factor → ℂ}

theorem start_slot (C : Factor → Factor → ℂ) (p : Factor) (a : Bool) :
    start C a (FreeAlgebra.ι ℂ p) = FreeAlgebra.ι ℂ p := by
  simpa [word] using start_one C p a

theorem full_three (h : Parity C) (p q t : Factor) :
    start C true (word [p,q,t]) =
      word [p,q,t] - C q t • word [p] -
        (C p q • word [t] + (switch p q * C p t) • word [q]) := by
  rw [word_cons,insert_word p h,complete_two]
  rw [partial_word]
  simp [cut,map_add,map_smul,start_one,word_cons,word_nil,mul_sub,
    mul_smul_comm,smul_smul,start_unit,start_slot]

theorem four_odd (h : Parity C) (p q t v : Factor)
    (a : C p t = 0) (b : C p v = 0) (c : C t v = 0) (d : C q v = 0) :
    start C false (word [p,q,t,v]) = word [p,q,t,v] -
      C q t • word [p,v] - C p q • word [t,v] := by
  rw [word_cons,insert_word p h,full_three h]
  have e : partialPair C p (word [q,t,v]) = C p q • word [t,v] := by
    rw [partial_word]
    simp [cut,a,b]
  rw [e,map_smul,start_two]
  simp [c,d,word_cons,mul_sub,mul_smul_comm]

end ColumnTwist

#print axioms ColumnTwist.start_slot
#print axioms ColumnTwist.full_three
#print axioms ColumnTwist.four_odd
