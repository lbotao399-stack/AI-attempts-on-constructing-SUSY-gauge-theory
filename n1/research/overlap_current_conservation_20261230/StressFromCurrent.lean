import BalanceDerivative
import FirstDivergence
import ThirdDivergence
import Components

/-!
# Conservation of one chirality implies conservation of stress
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem stress_from_div (s : Seed T) (j : ∀ a, ∑ μ, T.der μ (T.J μ a) = 0) (ν : Fin 4) :
    ∑ μ, T.der μ (T.Θ μ ν) = 0 := by
  apply components (X := fun b => ∑ μ, T.der μ (T.Θ μ b)) _ ν
  intro a b
  have z := congrArg (T.δb b) (j a)
  simp only [map_sum, (commuting_charge s _ _ _).2, s.δbJ, map_smul, map_add, map_zero] at z
  have pos : (T.a : ℂ) ≠ 0 := ofReal_ne_zero.mpr s.a_pos.ne'
  rw [← Finset.smul_sum, Finset.sum_comm] at z
  simp only [← Finset.smul_sum, Finset.sum_add_distrib, first_div s, third_div s,
    smul_zero, add_zero] at z
  exact (smul_eq_zero.mp z).resolve_left pos

#print axioms CurrentBalance.stress_from_div
end CurrentBalance
