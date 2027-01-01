import ColumnTwist.Permutation

/-! Equivalence of the signed derivative recursion with the sum over possible partners, and the full Wick insertion formula. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C : Factor → Factor → ℂ} (p : Factor)

theorem partial_sum (h : Parity C) (l : List Factor) :
    partialPair C p (word l) =
      ∑ j : Fin l.length, (crossing l j * C p l[j]) • word (l.eraseIdx j.val) := by
  induction l with
  | nil => simp [partial_word,cut]
  | cons q l ih =>
    erw [word_cons,differentiate,ih,Fin.sum_univ_succ,crossing_zero,one_mul,
       Finset.mul_sum,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    erw [crossing_term h p q l j,Fin.val_succ,List.eraseIdx_cons_succ,word_cons,mul_smul_comm,
      smul_smul]

theorem insert_word (h : Parity C) (l : List Factor) (a : Bool) :
    start C a (FreeAlgebra.ι ℂ p * word l) =
    FreeAlgebra.ι ℂ p * start C true (word l) - start C a (partialPair C p (word l)) := by
  rw [← word_cons,start_word,expansion,start_word,partial_sum p h,map_sum]
  simp only [map_smul,start_word]

theorem insert_linear (h : Parity C) (V : Raw) (a : Bool) :
    start C a (FreeAlgebra.ι ℂ p * V) =
    FreeAlgebra.ι ℂ p * start C true V - start C a (partialPair C p V) := by
  induction mem_word V using Submodule.span_induction with
  | mem x hx => obtain ⟨l,rfl⟩ := hx; exact insert_word _ h l _
  | zero => simp
  | add x y _ _ b c => rw [mul_add,map_add,b,c,map_add,mul_add,map_add,map_add,add_sub_add_comm]
  | smul c x _ b => rw [mul_smul_comm,map_smul,b,map_smul,mul_smul_comm,map_smul,map_smul,smul_sub]

end ColumnTwist

#print axioms ColumnTwist.partial_sum
#print axioms ColumnTwist.insert_word
#print axioms ColumnTwist.insert_linear
