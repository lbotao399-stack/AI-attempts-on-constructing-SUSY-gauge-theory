import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Conditional
set_option maxHeartbeats 1000000


open Finset
open scoped InnerProductSpace
variable {ι α β E : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A quadratic version of the symmetric row sum bound. -/
theorem weight_sum (w : ι → ι → ℝ) (a : ι → ℝ) (D : ℝ)
    (symm : ∀ i j, w i j = w j i) (rows : ∀ i, ∑ j, w i j ≤ D)
    (pos : ∀ i, 0 ≤ a i) :
    ∑ i, ∑ j, w i j * (a i + a j) ≤ 2 * D * ∑ i, a i := by
  have h : ∑ i, ∑ j, w i j * a i ≤ D * ∑ i, a i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (rows i) (pos i)
  have e : ∑ i, ∑ j, w i j * a j = ∑ i, ∑ j, w i j * a i := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [symm i j]
  simp only [mul_add, sum_add_distrib]
  rw [e]
  linarith

theorem inner_expansion (A B : α → E) (x : α → ℝ) :
    ⟪∑ a, x a • A a, ∑ b, x b • B b⟫_ℝ =
    ∑ a, ∑ b, x a * x b * ⟪A a,B b⟫_ℝ := by
  rw [sum_inner]
  refine sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  exact sum_congr rfl fun b _ => by
    rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

theorem cell_energy (A : α → E) (x c : α → ℝ)
    (disjoint : ∀ a b, a ≠ b → ⟪A a,A b⟫_ℝ = 0)
    (cap : ∀ a, ‖A a‖ ≤ c a) :
    ‖∑ a, x a • A a‖^2 ≤ ∑ a, x a ^ 2 * c a ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_expansion]
  refine sum_le_sum fun a _ => ?_
  rw [sum_eq_single a,real_inner_self_eq_norm_sq, ←sq]
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cap a) 2)
      (sq_nonneg _)
  · intro b _ eb
    rw [disjoint a b (Ne.symm eb),mul_zero]
  · simp

theorem far_atom {r p q a b z : ℝ}
    (hr : 0 ≤ r) (hz : |z| ≤ r*p*q) :
    2 * (a*b*z) ≤ r * (p^2 * b^2 + q^2 * a^2) := by
  have h : a*b*z ≤ |a| * |b| * (r*p*q) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have e := mul_nonneg hr (sq_nonneg (p*|b|-q*|a|))
  simp only [sub_sq, mul_pow, sq_abs] at e
  linarith

theorem far_cells (A B : α → E) (x p q : α → ℝ) (r : ℝ)
    (hr : 0 ≤ r)
    (cap : ∀ a b, |⟪A a,B b⟫_ℝ| ≤ r*p a*q b) :
    2 * ⟪∑ a, x a • A a, ∑ b, x b • B b⟫_ℝ ≤
      r * ((∑ a, p a ^ 2) * (∑ a, x a ^ 2) + (∑ a, q a ^ 2) * (∑ a, x a ^ 2)) := by
  rw [inner_expansion]
  have h : ∑ a, ∑ b, 2 * (x a*x b*⟪A a,B b⟫_ℝ) ≤
      ∑ a, ∑ b, r * (p a ^ 2 * x b ^ 2 + q b ^ 2 * x a ^ 2) :=
    sum_le_sum fun a _ => sum_le_sum fun b _ => far_atom hr (cap a b)
  simp only [←mul_sum, sum_add_distrib, ←sum_mul] at h
  linarith

theorem short_cells (A B : E) :
    2 * ⟪A,B⟫_ℝ ≤ ‖A‖^2 + ‖B‖^2 := by
  linarith [real_inner_le_norm A B, sq_nonneg (‖A‖-‖B‖)]

#print axioms Overlap.Conditional.weight_sum
#print axioms Overlap.Conditional.inner_expansion
#print axioms Overlap.Conditional.cell_energy
#print axioms Overlap.Conditional.far_atom
#print axioms Overlap.Conditional.far_cells
#print axioms Overlap.Conditional.short_cells

end Overlap.Conditional
