import ColumnTwist.EraseSum

/-! The derivative with fixed leg satisfies the graded CAR with every other such derivative. The two covariances need not coincide or be skew on their even or odd blocks. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C D : Factor → Factor → ℂ}

theorem switch_swap (p q : Factor) : switch p q = switch q p := by
  simp [switch,and_comm]

theorem switch_unit (p q : Factor) : switch p q * switch p q = 1 := by
  unfold switch
  split <;> simp

theorem match_right (h : Parity D) (p q k : Factor) :
    switch p q * (switch p k * D q k) = D q k := by
  by_cases e : D q k = 0
  · simp [e]
  · have t : switch p k = switch p q := by rw [switch,switch,h q k e]
    rw [t,← mul_assoc,switch_unit,one_mul]

theorem match_left (h : Parity C) (p q k : Factor) :
    switch q k * C p k = switch p q * C p k := by
  by_cases e : C p k = 0
  · simp [e]
  · rw [switch_swap q k,switch,switch,h p k e]

theorem exchange_partial (h : Parity C) (d : Parity D) (p q : Factor) (l : List Factor) :
    partialPair C p (partialPair D q (word l)) =
      switch p q • partialPair D q (partialPair C p (word l)) := by
  induction l with
  | nil => simp [partial_word,cut]
  | cons k l ih =>
    rw [word_cons,differentiate,differentiate,map_add,map_smul,map_smul,differentiate,
      map_add,map_smul,map_smul,differentiate,ih]
    simp only [smul_add,smul_smul,mul_smul_comm,match_left h p q k,
      mul_assoc,match_right d p q k]
    simp only [mul_left_comm,mul_comm,mul_assoc]
    abel

end ColumnTwist

#print axioms ColumnTwist.switch_swap
#print axioms ColumnTwist.switch_unit
#print axioms ColumnTwist.match_right
#print axioms ColumnTwist.match_left
#print axioms ColumnTwist.exchange_partial
