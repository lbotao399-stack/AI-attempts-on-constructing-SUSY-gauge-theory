import ContractionRows
import SpinDual
import SpinParts

/-!
# The axial improvements vanish on the three symmetric spinor components
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

theorem strip_row00 (T : Theory) :
    test T (row 0 0) (up T) =
      test T (row 0 0) T.Θ := by
  rw [expand_row00, expand_row00]
  simp only [skew_up, dual01, dual02, dual13, dual23,
    flip_skew T T.C1 1 3, flip_skew T T.C1 0 2]
  module

theorem strip_row11 (T : Theory) :
    test T (row 1 1) (up T) =
      test T (row 1 1) T.Θ := by
  rw [expand_row11, expand_row11]
  simp only [skew_up, dual01, dual02, dual13, dual23,
    flip_skew T T.C1 1 3, flip_skew T T.C1 0 2]
  module

theorem strip_rowsum (T : Theory) :
    test T (row 0 1) (up T) + test T (row 1 0) (up T) =
      test T (row 0 1) T.Θ + test T (row 1 0) T.Θ := by
  rw [expand_row01, expand_row10, expand_row01, expand_row10]
  simp only [skew_up, dual03, dual12]
  module

#print axioms TraceBalance.strip_row00
#print axioms TraceBalance.strip_row11
#print axioms TraceBalance.strip_rowsum
end TraceBalance
