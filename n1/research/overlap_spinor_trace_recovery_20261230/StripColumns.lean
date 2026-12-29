import ContractionColumns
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

theorem strip_col00 (T : Theory) :
    test T (col 0 0) (down T) =
      test T (col 0 0) T.Θ := by
  rw [expand_col00, expand_col00]
  simp only [skew_down, dual01, dual02, dual13, dual23,
    flip_skew T T.C1 1 3, flip_skew T T.C1 0 2]
  module

theorem strip_col11 (T : Theory) :
    test T (col 1 1) (down T) =
      test T (col 1 1) T.Θ := by
  rw [expand_col11, expand_col11]
  simp only [skew_down, dual01, dual02, dual13, dual23,
    flip_skew T T.C1 1 3, flip_skew T T.C1 0 2]
  module

theorem strip_colsum (T : Theory) :
    test T (col 0 1) (down T) + test T (col 1 0) (down T) =
      test T (col 0 1) T.Θ + test T (col 1 0) T.Θ := by
  rw [expand_col01, expand_col10, expand_col01, expand_col10]
  simp only [skew_down, dual03, dual12]
  module

#print axioms TraceBalance.strip_col00
#print axioms TraceBalance.strip_col11
#print axioms TraceBalance.strip_colsum
end TraceBalance
