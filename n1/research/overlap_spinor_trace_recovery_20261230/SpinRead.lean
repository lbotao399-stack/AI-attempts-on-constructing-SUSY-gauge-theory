import SpinTensor
import SpinVariation

/-!
# The contracted rows and columns have only alternating scalar data
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem row_value (s : Seed T) (d : SpinData T) (a b : Fin 2) :
    (T.a : ℂ) • test T (row a b) (up T) = -(T.r * eps a b) • T.Fb := by
  rw [← read_row s, d.J_trace, map_smul]
  have z : eps 0 1 = 1 := rfl
  rw [z]
  linear_combination (norm := module) T.r • tensor_right s d a b

theorem col_value (s : Seed T) (d : SpinData T) (a b : Fin 2) :
    (T.a : ℂ) • test T (col a b) (down T) = -(T.rb * eps a b) • T.F := by
  rw [← read_col s, d.Jb_trace, map_smul]
  have z : epsd 0 1 = -1 := rfl
  rw [z]
  linear_combination (norm := module) (-T.rb) • tensor_left s d a b

#print axioms TraceBalance.row_value
#print axioms TraceBalance.col_value
end TraceBalance
