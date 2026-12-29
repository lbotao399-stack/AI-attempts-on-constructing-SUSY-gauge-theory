import SpinSkew

/-!
# The four col contractions
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex
open GoT GoT.Theory
namespace TraceBalance
variable {T : Theory}

theorem expand_col00 (T : Theory) (W : Fin 4 → Fin 4 → T.L) :
    test T (col 0 0) W =
      I • skew T W 0 1 + skew T W 0 2 - skew T W 1 3 + I • skew T W 2 3 := by
  simp [test, col, skew, tr, Fin.sum_univ_four, tm, pauli, Complex.I_mul_I]
  module

theorem expand_col01 (T : Theory) (W : Fin 4 → Fin 4 → T.L) :
    test T (col 0 1) W =
      tr T W - I • skew T W 0 3 - I • skew T W 1 2 := by
  simp [test, col, skew, tr, Fin.sum_univ_four, tm, pauli, Complex.I_mul_I]
  module

theorem expand_col10 (T : Theory) (W : Fin 4 → Fin 4 → T.L) :
    test T (col 1 0) W =
      -tr T W - I • skew T W 0 3 - I • skew T W 1 2 := by
  simp [test, col, skew, tr, Fin.sum_univ_four, tm, pauli, Complex.I_mul_I]
  module

theorem expand_col11 (T : Theory) (W : Fin 4 → Fin 4 → T.L) :
    test T (col 1 1) W =
      -I • skew T W 0 1 + skew T W 0 2 - skew T W 1 3 - I • skew T W 2 3 := by
  simp [test, col, skew, tr, Fin.sum_univ_four, tm, pauli, Complex.I_mul_I]
  module

#print axioms TraceBalance.expand_col00
#print axioms TraceBalance.expand_col01
#print axioms TraceBalance.expand_col10
#print axioms TraceBalance.expand_col11
end TraceBalance
