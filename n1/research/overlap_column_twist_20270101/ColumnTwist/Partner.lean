import ColumnTwist.EraseSum

/-! Induction over a word and each of its potential partners. It applies to the complete linear polynomial after a single contraction. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

theorem by_partners {P : List Factor → Prop} (z : P [])
    (s : ∀ p l, P l → (∀ j : Fin l.length, P (l.eraseIdx j.val)) → P (p::l))
    (l : List Factor) : P l := by
  suffices e : ∀ (t : List Factor) (_ : Bool), P t from e l true
  intro t b
  induction t,b using expansion.induct with
  | case1 => exact z
  | case2 => exact z
  | case3 p v _ h k => exact s p v h k

theorem pass_cut {C : Factor → Factor → ℂ} (h : Parity C)
    (T U : Module.End ℂ Raw) (p : Factor) (l : List Factor)
    (e : ∀ j : Fin l.length, T (word (l.eraseIdx j.val)) = U (word (l.eraseIdx j.val))) :
    T (partialPair C p (word l)) = U (partialPair C p (word l)) := by
  rw [partial_sum p h,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,map_smul,e j]

end ColumnTwist

#print axioms ColumnTwist.by_partners
#print axioms ColumnTwist.pass_cut
