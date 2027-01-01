import ColumnTwist.EraseSum

/-! Linearity of a single open contraction. On words with at least one factor the zero-covariance start is the identity with either flag. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C D : Factor → Factor → ℂ}

theorem parity_sum (h : Parity C) (d : Parity D) : Parity (C+D) := by
  intro p q e
  by_cases t : C p q = 0
  · apply d
    simpa [t] using e
  exact h p q t

theorem parity_neg (h : Parity C) : Parity (-C) := by
  intro p q e
  exact h _ _ (by simpa using e)

theorem partial_add (h : Parity C) (d : Parity D) (p : Factor) (l : List Factor) :
    partialPair (C+D) p (word l) = partialPair C p (word l) + partialPair D p (word l) := by
  rw [partial_sum p (parity_sum h d),partial_sum p h,partial_sum p d]
  simp only [Pi.add_apply,mul_add,add_smul,Finset.sum_add_distrib]

theorem zero_word (l : List Factor) (a : Bool) (e : l ≠ [] ∨ a = true) :
    start 0 a (word l) = word l := by
  induction l generalizing a with
  | nil =>
    have h := e.resolve_left (by simp)
    rw [start_word,h,expansion,word_nil]
    simp
  | cons p l ih =>
    have b := ih true (Or.inr rfl)
    rw [start_word] at b
    rw [start_word,expansion,b,word_cons]
    simp

theorem zero_start (a : Bool) {d : ℕ} {P : Raw} (h : P ∈ rawDim d) :
    start 0 a P = P := by
  induction h using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨l,t,_,rfl⟩ := hx
    exact zero_word l a (Or.inl t)
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,h,k]
  | smul _ _ _ h => rw [map_smul,h]

end ColumnTwist

#print axioms ColumnTwist.parity_sum
#print axioms ColumnTwist.parity_neg
#print axioms ColumnTwist.partial_add
#print axioms ColumnTwist.zero_word
#print axioms ColumnTwist.zero_start
