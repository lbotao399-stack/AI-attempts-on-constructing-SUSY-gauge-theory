import BalanceDerivative

/-!
# The divergence of the trace adjustment is zero
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem first_div (s : Seed T) (ν : Fin 4) :
    ∑ μ, T.der μ (T.C1 μ ν) = 0 := by
  simp only [C1, map_sub, apply_ite (T.der _), map_zero, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, divR, map_sum]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun μ _ => commuting_der s μ ν (T.R μ))

#print axioms CurrentBalance.first_div
end CurrentBalance
