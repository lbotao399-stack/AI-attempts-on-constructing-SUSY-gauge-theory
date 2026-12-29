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

theorem lc01 (k l : Fin 4) :
    lc 0 1 k l = if k = 2 ∧ l = 3 then -1 else if k = 3 ∧ l = 2 then 1 else 0 := by
  simp [lc, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.det_fin_two]
  split_ifs <;> first | (exfalso; omega) | ring

#print axioms TraceBalance.lc01
end TraceBalance
