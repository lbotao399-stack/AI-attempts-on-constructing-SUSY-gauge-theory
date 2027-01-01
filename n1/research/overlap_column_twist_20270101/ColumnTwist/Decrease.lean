import ColumnTwist.Allowance
import ColumnTwist.Erasure
import ColumnTwist.Pairs

/-! Every proper term loses at least six in doubled weight. Neither diagonal nor colour assumptions are necessary. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable (C : Factor → Factor → ℂ)

theorem deleted (p : Factor) (l : List Factor) (j : Fin l.length) :
    wordWeight (l.eraseIdx j.val) + 6 ≤ wordWeight (p :: l) := by
  have h := dim_erase l j
  have a := factor_min p
  have b := factor_min l[j]
  change _ ≤ p.1.weight + wordWeight l
  omega

theorem bounded (l : List Factor) (a : Bool) :
    expansion C l a ∈ room a (wordWeight l) 0 := by
  induction l,a using expansion.induct with
  | case1 => simpa [expansion,word] using room_word [] (Or.inr rfl)
  | case2 a h => simp [expansion,h]
  | case3 p l a ih ih' =>
    rw [expansion]
    refine Submodule.sub_mem _ (prepend ih) ?_
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact room_mono (by have := deleted p l j; omega) (ih' j)

theorem drop (l : List Factor) (a : Bool) (e : l ≠ [] ∨ a = true) :
    expansion C l a - word l ∈ room a (wordWeight l) 6 := by
  induction l,a using expansion.induct with
  | case1 => simp [expansion,word]
  | case2 a h => simp [h] at e
  | case3 p l a ih _ =>
    rw [expansion,word_cons,sub_right_comm,← mul_sub]
    refine Submodule.sub_mem _ (prepend (ih (Or.inr rfl))) ?_
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact room_mono (d := wordWeight (l.eraseIdx j.val)) (k := 0)
      (e := wordWeight (p::l)) (j := 6) (deleted p l j) (bounded C (l.eraseIdx j.val) a)

end ColumnTwist

#print axioms ColumnTwist.deleted
#print axioms ColumnTwist.bounded
#print axioms ColumnTwist.drop
