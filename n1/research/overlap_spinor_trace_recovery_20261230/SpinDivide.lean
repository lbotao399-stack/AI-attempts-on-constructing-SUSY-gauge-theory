import SpinRead

/-!
# Solve the scalar equations using positivity of the normalization
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem row_solution (s : Seed T) (d : SpinData T) (a b : Fin 2) :
    test T (row a b) (up T) = eps a b • (-(T.r / T.a) • T.Fb) := by
  have nz := ofReal_ne_zero.mpr s.a_pos.ne'
  apply smul_right_injective _ nz
  dsimp only
  rw [row_value s d, smul_smul, smul_smul]
  congr 1
  field_simp
  ring

theorem col_solution (s : Seed T) (d : SpinData T) (a b : Fin 2) :
    test T (col a b) (down T) = eps a b • (-(T.rb / T.a) • T.F) := by
  have nz := ofReal_ne_zero.mpr s.a_pos.ne'
  apply smul_right_injective _ nz
  dsimp only
  rw [col_value s d, smul_smul, smul_smul]
  congr 1
  field_simp
  ring

#print axioms TraceBalance.row_solution
#print axioms TraceBalance.col_solution
end TraceBalance
