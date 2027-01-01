import ColumnTwist.Compose

/-! Inversion for the actual empty-omitting start. On a polynomial with no constant term the inverse uses the negative covariance and the same omission rule. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable {C D : Factor → Factor → ℂ}

theorem compose (h : Parity C) (d : Parity D) (P : Raw) (a b : Bool)
    (e : a = true → b = true) :
    start C a (start D b P) = start (C+D) a P := by
  induction mem_word P using Submodule.span_induction with
  | mem _ hx => obtain ⟨l,rfl⟩ := hx; exact starts_word h d l a b e
  | zero => simp
  | add x y _ _ u v => rw [map_add,map_add,u,v,map_add]
  | smul c x _ u => rw [map_smul,map_smul,u,map_smul]

theorem undo (h : Parity C) {d : ℕ} {P : Raw} (v : P ∈ rawDim d) :
    start (-C) false (start C false P) = P := by
  rw [compose (parity_neg h) h P _ _ id,neg_add_cancel,zero_start _ v]

theorem redo (h : Parity C) {d : ℕ} {P : Raw} (v : P ∈ rawDim d) :
    start C false (start (-C) false P) = P := by
  rw [compose h (parity_neg h) P _ _ id,add_neg_cancel,zero_start _ v]

theorem faithful (h : Parity C) {d e : ℕ} {P R : Raw} (v : P ∈ rawDim d)
    (w : R ∈ rawDim e) (k : start C false P = start C false R) : P = R := by
  rw [← undo h v,← undo h w,k]

end ColumnTwist

#print axioms ColumnTwist.compose
#print axioms ColumnTwist.undo
#print axioms ColumnTwist.redo
#print axioms ColumnTwist.faithful
