import ColumnTwist.Inverse
import ColumnTwist.Gauge

/-! The projected Wick change of coordinates is invertible on each actual gauge-invariant space, preserving its filtration and charge. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
open XuGap.ActualFiniteSU2OverlapU01
namespace ColumnTwist

variable {C : Factor → Factor → ℂ}

theorem invariant_neg (h : Invariant C) : Invariant (-C) := by
  intro u p q
  simp only [Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,h u p q]

def basisChange (h : Parity C) (e : Invariant C) (d : ℕ) :
    polyDim d ≃ₗ[ℂ] polyDim d where
  toFun V := ⟨start C false V, gauge h e V.2⟩
  invFun V := ⟨start (-C) false V, gauge (parity_neg h) (invariant_neg e) V.2⟩
  left_inv V := Subtype.ext (undo h V.2.1)
  right_inv V := Subtype.ext (redo h V.2.1)
  map_add' V W := Subtype.ext (map_add _ (V:Raw) (W:Raw))
  map_smul' c V := Subtype.ext (map_smul (start C false) c (V:Raw))

theorem basis_turns (h : Parity C) (b : Invariant C) (k : Balanced C)
    {d : ℕ} (V : polyDim d) :
    (basisChange h b d ⟨rawQuarter V,rawQuarter_dim V.2⟩).val =
      rawQuarter (basisChange h b d V).val :=
  (intertwine k false _).symm

theorem basis_top (h : Parity C) (b : Invariant C)
    {d m : ℕ} (V : polyDim d) (e : d < m+6) :
    WeightTurn.piece m (basisChange h b d V).val = WeightTurn.piece m V :=
  top _ V.2.1 e

end ColumnTwist

#print axioms ColumnTwist.invariant_neg
#print axioms ColumnTwist.basis_turns
#print axioms ColumnTwist.basis_top
