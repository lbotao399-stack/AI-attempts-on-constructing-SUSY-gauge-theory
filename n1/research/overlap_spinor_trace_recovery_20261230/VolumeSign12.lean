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

theorem lc12 (k l : Fin 4) :
    lc 1 2 k l = if k = 0 ∧ l = 3 then -1 else if k = 3 ∧ l = 0 then 1 else 0 := by
  simp [lc, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.det_fin_two,
    show Fin.succAbove (2 : Fin 3) (0 : Fin 2) = 0 from rfl,
    show Fin.succAbove (2 : Fin 3) (1 : Fin 2) = 1 from rfl,
    show Fin.succAbove (0 : Fin 4) (2 : Fin 3) = 3 from rfl,
    show Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 from rfl,
    show Fin.succAbove (2 : Fin 4) (0 : Fin 3) = 0 from rfl,
    show Fin.succAbove (2 : Fin 4) (1 : Fin 3) = 1 from rfl,
    show Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 from rfl,
    show Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 from rfl]
  all_goals split_ifs <;> first | (exfalso; omega) | ring

#print axioms TraceBalance.lc12
end TraceBalance
