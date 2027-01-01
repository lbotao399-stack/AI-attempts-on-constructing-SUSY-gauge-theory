import LatticeCharacter.Labels

/-! A projection onto words of exactly one doubled dimension. In particular, colours and all ordered covariant derivative directions remain part of the coefficients. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

def piece (m : ℕ) : Module.End ℂ Raw :=
  (Finsupp.lift Raw ℂ (FreeMonoid Factor)
    (fun w => if wordWeight w.toList = m then word w.toList else 0)).comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearEquiv.toLinearMap

theorem piece_word (m : ℕ) (l : List Factor) :
    piece m (word l) = if wordWeight l = m then word l else 0 := by
  change Finsupp.lift Raw ℂ (FreeMonoid Factor) _ (FreeAlgebra.equivMonoidAlgebraFreeMonoid (word l)) = _
  rw [equiv_word, Finsupp.lift_apply, Finsupp.sum_single_index (by simp),one_smul]
  rfl

theorem pick (m : ℕ) (l : List Factor) (P : Raw) :
    coeffL l (piece m P) = if wordWeight l = m then coeffL l P else 0 := by
  induction mem_word P using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    rw [piece_word]
    by_cases e : w = l
    · rw [e]
      split <;> simp
    · have f : coeffL l (word w) = 0 := (coeff_word l w).trans (if_neg e)
      split_ifs <;> simp [f]
  | zero => simp
  | add x y _ _ a b => rw [map_add,map_add,a,b,map_add]; split <;> simp
  | smul c x _ a => rw [map_smul,map_smul,a,map_smul]; split <;> simp

theorem ext_coeff {P Q : Raw} (h : ∀ l, coeffL l P = coeffL l Q) : P = Q := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  ext w
  exact h w.toList

end WeightTurn

#print axioms WeightTurn.piece_word
#print axioms WeightTurn.pick
#print axioms WeightTurn.ext_coeff
