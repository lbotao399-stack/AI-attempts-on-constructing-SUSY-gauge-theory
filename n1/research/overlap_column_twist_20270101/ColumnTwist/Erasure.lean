import WeightTurn.Block

/-! Bookkeeping at one deletion, with positions retained even for repeated factors. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

def chi (l : List Factor) : ℂ := (l.map factorPhase).prod

theorem chi_cons (p : Factor) (l : List Factor) :
    chi (p::l) = factorPhase p * chi l := rfl

theorem chi_erase (l : List Factor) (j : Fin l.length) :
    chi l = factorPhase l[j] * chi (l.eraseIdx j.val) := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons p t ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [chi_cons,Fin.val_succ,List.getElem_cons_succ,List.eraseIdx_cons_succ]
      rw [ih i,mul_left_comm]
      rfl

theorem dim_erase (l : List Factor) (j : Fin l.length) :
    wordWeight l = l[j].1.weight + wordWeight (l.eraseIdx j.val) := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons p t ih =>
    cases j using Fin.cases with
    | zero => rfl
    | succ i =>
      simp only [Fin.val_succ,List.getElem_cons_succ,List.eraseIdx_cons_succ]
      change p.1.weight + wordWeight t =
        t[i].1.weight + (p.1.weight + wordWeight (t.eraseIdx i.val))
      rw [ih i,Nat.add_left_comm]

end ColumnTwist

#print axioms ColumnTwist.chi_cons
#print axioms ColumnTwist.chi_erase
#print axioms ColumnTwist.dim_erase
