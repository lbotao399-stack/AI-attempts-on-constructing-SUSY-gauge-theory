import ColumnTwist.Pairs
import ColumnTwist.Erasure

/-! Character of the partial pairing sum with all permutation signs. Each nonzero contraction cancels exactly two inverse phases. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C : Factor → Factor → ℂ}

theorem remove_pair (h : Balanced C) (p : Factor) (l : List Factor) (j : Fin l.length)
    (e : C p l[j] ≠ 0) : chi (p :: l) = chi (l.eraseIdx j.val) := by
  rw [chi_cons,chi_erase l j,← mul_assoc,h p l[j] e,one_mul]

theorem expansion_phase (h : Balanced C) (l : List Factor) (a : Bool) :
    rawQuarter (expansion C l a) = chi l • expansion C l a := by
  induction l,a using expansion.induct with
  | case1 => simp [expansion,chi]
  | case2 a ha => simp [expansion,chi,ha]
  | case3 p l a ih ih' =>
    rw [expansion,map_sub,map_mul,rawQuarter_gen,ih,smul_mul_smul_comm,map_sum,
      smul_sub,Finset.smul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases e : C p l[j.val] = 0
    · simp [e]
    · rw [map_smul,ih' j,remove_pair h p l j e,smul_comm]

theorem intertwine (h : Balanced C) (a : Bool) (P : Raw) :
    rawQuarter (start C a P) = start C a (rawQuarter P) := by
  induction mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,rfl⟩ := hx
    rw [rawQuarter_word,map_smul,start_word,expansion_phase h]
    rfl
  | zero => simp
  | add x y _ _ u v => rw [map_add,map_add,u,v,map_add,map_add]
  | smul c x _ u => rw [map_smul,map_smul,u,map_smul,map_smul]

end ColumnTwist

#print axioms ColumnTwist.remove_pair
#print axioms ColumnTwist.expansion_phase
#print axioms ColumnTwist.intertwine
