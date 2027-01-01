import TargetOverlapRow.Chord

/-! The adjoint derivative is exactly a signed two-evaluation difference on SU(2). -/

namespace TargetOverlapRow
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section

open Matrix

theorem skew (a : Fin 3) : star (Complex.I • pauli a) = -(Complex.I • pauli a) := by
  rw [star_smul, pauli_adjoint, Complex.star_def, Complex.conj_I, neg_smul]

theorem diagonal (a b : Fin 3) :
    (arc a angle).val * pauli b * star (arc a angle).val -
    (arc a (-angle)).val * pauli b * star (arc a (-angle)).val =
      (Complex.I • pauli a) * pauli b - pauli b * (Complex.I • pauli a) := by
  rw [(values a).1, (values a).2, star_smul, star_smul, star_add, star_sub,
    star_one, skew, star_trivial, sub_neg_eq_add, ← sub_eq_add_neg]
  exact rotate_pair _ _ (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)])

theorem chord (a : Fin 3) :
    ad (Complex.I • pauli a) = adjoint (arc a angle) - adjoint (arc a (-angle)) := by
  ext b c
  rw [Matrix.sub_apply]
  simp only [ad, adjoint, Matrix.of_apply, ← mul_sub, ← Matrix.trace_sub, ← diagonal a c]

end
end TargetOverlapRow

#print axioms TargetOverlapRow.skew
#print axioms TargetOverlapRow.diagonal
#print axioms TargetOverlapRow.chord
