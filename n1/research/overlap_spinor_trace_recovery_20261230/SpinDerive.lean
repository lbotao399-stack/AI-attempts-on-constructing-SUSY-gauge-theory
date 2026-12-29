import SpinScalar
import SpinDivide
import SpinSymmetry

/-!
# Two trace identities and symmetry without either tensor assumption
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem derive : Consequences := by
  intro T s d
  exact ⟨col_scalar T _ (col_solution s d), row_scalar T _ (row_solution s d),
    symmetric T _ _ (row_solution s d) (col_solution s d)⟩

#print axioms TraceBalance.derive
end TraceBalance
