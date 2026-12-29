import GoT.Defs

/-!
# Signs of the Euclidean volume form
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

theorem lc02 (k l : Fin 4) :
    lc 0 2 k l = if k = 3 ∧ l = 1 then -1 else if k = 1 ∧ l = 3 then 1 else 0 := by
  simp [lc, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.det_fin_two]
  split_ifs <;> first | (exfalso; omega) | ring

#print axioms TraceBalance.lc02
end TraceBalance
