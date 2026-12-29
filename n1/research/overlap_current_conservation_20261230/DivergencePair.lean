import GoT.Defs

/-!
# The vector divergence is half the alternating spinor contraction
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace CurrentBalance
variable {T : Theory}

theorem contract (T : Theory) (X : Fin 4 → T.L) :
    T.dd 0 0 (T.bi X 1 1) - T.dd 0 1 (T.bi X 1 0) -
    T.dd 1 0 (T.bi X 0 1) + T.dd 1 1 (T.bi X 0 0) =
      (2 : ℂ) • ∑ μ, T.der μ (X μ) := by
  simp [dd, bi, Fin.sum_univ_four, LinearMap.sum_apply, tm, pauli, map_add, map_smul,
    smul_smul, Complex.I_mul_I]
  module

#print axioms CurrentBalance.contract
end CurrentBalance
