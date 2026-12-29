import SpinRead
import SpinParts
import ContractionRows
import ContractionColumns

/-!
# The alternating coefficient reads exactly the trace
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex
open GoT GoT.Theory LocalStress
namespace TraceBalance
variable {T : Theory}

theorem row_scalar (T : Theory) (y : T.L)
    (r : ∀ a b, test T (row a b) (up T) = eps a b • y) :
    ∑ μ, T.Θ μ μ - (3 / 2 : ℂ) • T.divR = y := by
  have e := r 0 1
  have f := r 1 0
  rw [expand_row01, tr_up, show eps 0 1 = 1 from rfl, one_smul] at e
  rw [expand_row10, tr_up, show eps 1 0 = -1 from rfl, neg_one_smul] at f
  change tr T T.Θ - _ = y
  linear_combination (norm := module) (1/2 : ℂ) • e - (1/2 : ℂ) • f

theorem col_scalar (T : Theory) (y : T.L)
    (r : ∀ a b, test T (col a b) (down T) = eps a b • y) :
    ∑ μ, T.Θ μ μ + (3 / 2 : ℂ) • T.divR = y := by
  have e := r 0 1
  have f := r 1 0
  rw [expand_col01, tr_down, show eps 0 1 = 1 from rfl, one_smul] at e
  rw [expand_col10, tr_down, show eps 1 0 = -1 from rfl, neg_one_smul] at f
  change tr T T.Θ + _ = y
  linear_combination (norm := module) (1/2 : ℂ) • e - (1/2 : ℂ) • f

#print axioms TraceBalance.row_scalar
#print axioms TraceBalance.col_scalar
end TraceBalance
