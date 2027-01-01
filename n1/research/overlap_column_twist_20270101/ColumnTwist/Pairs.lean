import ColumnTwist.Types

/-! Short (6) as a sum over disjoint position pairs. The flag is true exactly when an empty suffix may contribute. This keeps complete contractions in proper suffixes. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable (C : Factor → Factor → ℂ)

def expansion : List Factor → Bool → Raw
  | [],a => if a then 1 else 0
  | p::l,a => FreeAlgebra.ι ℂ p * expansion l true -
      ∑ j : Fin l.length, (crossing l j * C p l[j]) • expansion (l.eraseIdx j.val) a
termination_by l _ => l.length
decreasing_by all_goals simp_wf <;> (have := List.length_eraseIdx_le l j; omega)

def start (a : Bool) : Module.End ℂ Raw :=
  (Finsupp.lift Raw ℂ (FreeMonoid Factor) (fun w => expansion C w.toList a)).comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearEquiv.toLinearMap

theorem start_word (a : Bool) (l : List Factor) :
    start C a (word l) = expansion C l a := by
  change Finsupp.lift Raw ℂ (FreeMonoid Factor) _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid (word l)) = _
  rw [equiv_word,Finsupp.lift_apply,Finsupp.sum_single_index (by simp),one_smul]
  rfl

theorem start_one (p : Factor) (a : Bool) : start C a (word [p]) = word [p] := by
  rw [start_word]
  simp [expansion,word]

theorem start_two (p q : Factor) :
    start C false (word [p,q]) = word [p,q] := by
  rw [start_word]
  simp [expansion,word]

theorem complete_two (p q : Factor) :
    start C true (word [p,q]) = word [p,q] - C p q • (1:Raw) := by
  rw [start_word]
  simp [expansion,word,Fin.sum_univ_one,crossing]

end ColumnTwist

#print axioms ColumnTwist.start_word
#print axioms ColumnTwist.start_one
#print axioms ColumnTwist.start_two
#print axioms ColumnTwist.complete_two
