import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Finite-bin contact accounting only. True local Ward polynomial/source symmetry and
uniform physical bounds are separate analytic propositions, not axioms here. -/
open scoped BigOperators
namespace D06R112Ward

theorem contact_B {ι : Type*} (s : Finset ι)
    (w U Up R0 Q : ι → ℝ) (P U0 : ℝ)
    (h : ∀ j ∈ s, P * Q j = Up j - U j - R0 j) :
    (∑ j ∈ s, w j * (Up j - R0 j)) -
      P * (U0 + ∑ j ∈ s, w j * Q j) =
      (∑ j ∈ s, w j * U j) - P * U0 := by
  have hs : P * (∑ j ∈ s, w j * Q j) =
      ∑ j ∈ s, w j * (Up j - U j - R0 j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    calc
      P * (w j * Q j) = w j * (P * Q j) := by ring
      _ = w j * (Up j - U j - R0 j) := by rw [h j hj]
  have hsplit : (∑ j ∈ s, w j * (Up j - R0 j)) =
      (∑ j ∈ s, w j * U j) + ∑ j ∈ s, w j * (Up j - U j - R0 j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [mul_add, hs, hsplit]
  ring

theorem contact_C {ι : Type*} (s : Finset ι)
    (w Up R0 : ι → ℝ) (P V4 : ℝ) :
    (V4 - P * ∑ j ∈ s, w j * R0 j) -
      P * (∑ j ∈ s, w j * (Up j - R0 j)) =
      V4 - P * ∑ j ∈ s, w j * Up j := by
  have hsplit : (∑ j ∈ s, w j * (Up j - R0 j)) =
      (∑ j ∈ s, w j * Up j) - ∑ j ∈ s, w j * R0 j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsplit]
  ring

theorem rational_clearing (z t : ℝ) (h : 1 - z/4 ≠ 0) :
    (z * (1-z/4)) * (t/(1-z/4)) = z*t := by
  have h' : 4 - z ≠ 0 := by
    intro hz
    apply h
    linarith
  field_simp [h']

theorem correction_fourth_order (w gamma delta M C : ℝ)
    (hM : 0 ≤ M)
    (hg : |gamma| ≤ M*w^2) (hd : |delta| ≤ C*w^2) :
    |gamma*delta| ≤ M*C*w^4 := by
  calc
    |gamma*delta| = |gamma| * |delta| := abs_mul _ _
    _ ≤ (M*w^2)*(C*w^2) := mul_le_mul hg hd (abs_nonneg _) (mul_nonneg hM (sq_nonneg _))
    _ = M*C*w^4 := by ring

theorem shift_debt_lock (κ f g h debt rhs : ℝ)
    (heq : κ*(f-debt)-(1+κ)*g+h = rhs) :
    κ*f-(1+κ)*g+h = rhs + κ*debt := by
  linarith

#print axioms contact_B
#print axioms contact_C
#print axioms rational_clearing
#print axioms correction_fourth_order
#print axioms shift_debt_lock
end D06R112Ward
