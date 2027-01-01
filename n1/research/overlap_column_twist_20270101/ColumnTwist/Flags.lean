import ColumnTwist.Pairs

/-! A boundary test for switching the treatment of empty terms. If only the inner operation discards constants, the exact missing term on a pair is the inner covariance. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

variable (C D : Factor → Factor → ℂ)

theorem flag_defect (p q : Factor) :
    start C true (start D false (word [p,q])) - start (C+D) true (word [p,q]) =
      D p q • (1:Raw) := by
  rw [start_two,complete_two,complete_two,Pi.add_apply,Pi.add_apply,add_smul]
  abel

theorem flag_ne {p q : Factor} (h : D p q ≠ 0) :
    start C true (start D false (word [p,q])) ≠ start (C+D) true (word [p,q]) := by
  rw [← sub_ne_zero,flag_defect]
  exact smul_ne_zero h one_ne_zero

end ColumnTwist

#print axioms ColumnTwist.flag_defect
#print axioms ColumnTwist.flag_ne
