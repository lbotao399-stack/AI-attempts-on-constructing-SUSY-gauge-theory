import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace FiniteSharedOccurrenceLift

/-- Any occurrence degree beyond the number of target odd generators
must repeat a physical source tag. -/
theorem target_collision {p r : ℕ} (a : Fin p → Fin r) (h : r < p) :
    ¬Function.Injective a := by
  intro ha
  have hh := Fintype.card_le_of_injective a ha
  simp at hh
  omega

/-- Genuine weighted monomial pullback does not enlarge its coefficient norm. -/
theorem monomial_weight {n : ℕ} (s ρ R : Fin n → ℝ)
    (hρ : ∀ i, 0 ≤ ρ i) (h : ∀ i, |s i| * ρ i ≤ R i) :
    ∏ i, |s i| * ρ i ≤ ∏ i, R i := by
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (abs_nonneg _) (hρ i)) (fun i _ => h i)

/-- Whole physical tag support requires at least volume/ballCost cover. -/
theorem cover_lower (n v c : ℝ) (hv : 0 < v) (h : n ≤ c*v) :
    n/v ≤ c := (div_le_iff₀ hv).mpr h

/-- Exact additive decomposition cannot lower the absolute full-tag-root price. -/
theorem full_support_lower {ι : Type*} [Fintype ι] (x c : ι → ℝ)
    (w c0 : ℝ) (hw : 0 ≤ w) (hc : ∀ i, c0 ≤ c i) :
    Real.exp (w*c0) * |∑ i, x i| ≤ ∑ i, Real.exp (w*c i) * |x i| := by
  calc
    _ ≤ Real.exp (w*c0) * ∑ i, |x i| := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, Real.exp (w*c0)*|x i| := Finset.mul_sum _ _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hc i) hw)) (abs_nonneg _)

/-- A large row applied to a bounded test forces at least the corresponding
row entry count lower bound. -/
theorem row_test_upper {n : ℕ} (a u : Fin n → ℝ) (A U : ℝ)
    (hA : 0 ≤ A) (ha : ∀ i, |a i| ≤ A) (hu : ∀ i, |u i| ≤ U) :
    |∑ i, a i*u i| ≤ n*A*U := by
  calc
    _ ≤ ∑ i, |a i*u i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, A*U := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (ha i) (hu i) (abs_nonneg _) hA
    _ = _ := by simp; ring

/-- Support inflation factor preserves coefficient inequality only after its
actual multiplicative support payment. -/
theorem support_factor (w c d : ℝ) :
    Real.exp (w*(c+d)) = Real.exp (w*c)*Real.exp (w*d) := by
  rw [mul_add, Real.exp_add]

#print axioms target_collision
#print axioms monomial_weight
#print axioms cover_lower
#print axioms full_support_lower
#print axioms row_test_upper
#print axioms support_factor
end FiniteSharedOccurrenceLift
