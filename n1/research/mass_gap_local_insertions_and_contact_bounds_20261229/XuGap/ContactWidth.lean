import Mathlib

/-!
Counting lemmas for an anisotropic three-leg contact. The two shorter
columns are left as whole transported partial sums before evaluating
their true square moments. All norms in these finite lemmas are real
nonnegative numbers.
-/
namespace XuGap.ContactWidth
open Finset

variable {α : Type*}

/-- Translation of either short leg does not change its counted energy. -/
theorem two_short [Fintype α] (l m : Equiv.Perm α) (x y z : α → ℝ) (D : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hz : ∀ i, z i ≤ D) (hd : 0 ≤ D) :
    2 * ∑ i, z i * x (l i) * y (m i) ≤
      D * ((∑ i, x i ^ 2) + (∑ i, y i ^ 2)) := by
  rw [← Equiv.sum_comp l (fun i => x i ^ 2), ← Equiv.sum_comp m (fun i => y i ^ 2),
    ← sum_add_distrib, mul_sum, mul_sum]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ 2 * (D * x (l i) * y (m i)) := by
      have h := mul_le_mul_of_nonneg_right (hz i) (hx (l i))
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (hy (m i))) (by norm_num)
    _ ≤ _ := by nlinarith [mul_nonneg hd (sq_nonneg (x (l i) - y (m i)))]

/-- Squared normalized partial sums can be summed across the largest
width at no logarithmic cost if one shorter row has a positive weight.
The input A is a geometric transfer matrix on allowed widths. -/
theorem transfer {β : Type*} (S : Finset α) (T : Finset β)
    (A : α → β → ℝ) (f : β → ℝ) (b : α → ℝ) (K : ℝ)
    (decay : ∀ j ∈ T, (∑ i ∈ S, A i j) ≤ K)
    (hpartial : ∀ i ∈ S, b i ^ 2 ≤ ∑ j ∈ T, A i j * f j ^ 2) :
    (∑ i ∈ S, b i ^ 2) ≤ K * ∑ j ∈ T, f j ^ 2 := by
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ T, A i j * f j ^ 2 := sum_le_sum hpartial
    _ = ∑ j ∈ T, (∑ i ∈ S, A i j) * f j ^ 2 := by
      rw [sum_comm]
      simp only [sum_mul]
    _ ≤ _ := by
      rw [mul_sum]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (decay j hj) (sq_nonneg _)

/-- Count all allowed broader ternary shells for a fixed shorter one. -/
theorem geometric (T : Finset ℕ) (j : ℕ) (x : ℝ)
    (p : 0 ≤ x) (q : x < 1) (h : ∀ i ∈ T, j ≤ i) :
    (∑ i ∈ T, x ^ (i-j)) ≤ (1 - x)⁻¹ := by
  let s := T.image (fun i => i-j)
  have eq : (∑ i ∈ s, x ^ i) = ∑ i ∈ T, x ^ (i-j) := by
    apply sum_image
    intro a ha b hb hab
    have ha' := h a ha
    have hb' := h b hb
    change a - j = b - j at hab
    omega
  rw [← eq, ← tsum_geometric_of_lt_one p q]
  exact (summable_geometric_of_lt_one p q).sum_le_tsum s (fun i _ => pow_nonneg p i)

/-- Sum over the largest leg. A positive shorter exponent gives
a square sum rather than a count of allowable widths. -/
theorem shell_product (S : Finset α) (v b c : α → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hv : ∀ i ∈ S, 0 ≤ v i)
    (hc : ∀ i ∈ S, c i ≤ 1) :
    2 * ∑ i ∈ S, v i * b i * c i ≤ (∑ i ∈ S, v i ^ 2) + ∑ i ∈ S, b i ^ 2 := by
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have bd := mul_le_mul_of_nonneg_left (hc i hi) (mul_nonneg (hv i hi) (hb i hi))
  nlinarith [sq_nonneg (v i - b i)]

/-- Pointwise largest-width rule for breaking ties without splitting
the shorter legs into individual summands. -/
theorem leader (i j k : ℕ) :
    ((j ≤ i ∧ k ≤ i) ∨ (i < j ∧ k ≤ j) ∨ (i < k ∧ j < k)) ∧
    ¬((j ≤ i ∧ k ≤ i) ∧ (i < j ∧ k ≤ j)) ∧
    ¬((j ≤ i ∧ k ≤ i) ∧ (i < k ∧ j < k)) ∧
    ¬((i < j ∧ k ≤ j) ∧ (i < k ∧ j < k)) := by omega

end XuGap.ContactWidth
#print axioms XuGap.ContactWidth.two_short
#print axioms XuGap.ContactWidth.transfer
#print axioms XuGap.ContactWidth.geometric
#print axioms XuGap.ContactWidth.shell_product
#print axioms XuGap.ContactWidth.leader
