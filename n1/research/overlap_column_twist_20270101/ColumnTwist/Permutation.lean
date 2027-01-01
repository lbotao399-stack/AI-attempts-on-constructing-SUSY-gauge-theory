import ColumnTwist.Deleting

/-! Counting the odd swaps in a single contraction, including at coincident labels. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

def Parity (C : Factor → Factor → ℂ) : Prop :=
  ∀ p q, C p q ≠ 0 → (kind p).isSome = (kind q).isSome

theorem crossing_zero (q : Factor) (l : List Factor) :
    crossing (q::l) ⟨0,Nat.succ_pos _⟩ = 1 := by
  simp [crossing]

theorem crossing_succ (q : Factor) (l : List Factor) (j : Fin l.length) :
    crossing (q::l) j.succ = switch l[j] q * crossing l j := by
  have e : (q::l)[j.succ] = l[j] := rfl
  simp only [crossing,e,switch,Fin.val_succ,List.take_succ_cons,List.filter_cons]
  cases a : (kind l[j]).isSome <;> cases (kind q).isSome
  all_goals
    change (kind l[j.val]).isSome = _ at a
    simp [pow_succ',a]

theorem crossing_term {C : Factor → Factor → ℂ} (h : Parity C)
    (p q : Factor) (l : List Factor) (j : Fin l.length) :
    crossing (q::l) j.succ * C p (q::l)[j.succ] =
      switch p q * (crossing l j * C p l[j]) := by
  rw [crossing_succ,mul_assoc]
  change switch l[j] q * (crossing l j * C p l[j]) = _
  by_cases t : C p l[j] = 0
  · rw [t,mul_zero,mul_zero,mul_zero]
  · rw [switch,switch,h _ _ t]

end ColumnTwist

#print axioms ColumnTwist.crossing_zero
#print axioms ColumnTwist.crossing_succ
#print axioms ColumnTwist.crossing_term
