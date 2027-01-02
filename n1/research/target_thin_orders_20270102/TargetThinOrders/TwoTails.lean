import TargetThinOrders.Shape

/-! Summation on both sides of a two-step balance point. -/

namespace TargetThinOrders
noncomputable section
open Finset Filter
open scoped Topology
variable {c : ℕ → ℝ} {t A : ℝ} {k : ℕ}
theorem Shape.fall (h : Shape c) {i j : ℕ} (hij : i ≤ j)
    (hi : 0 < c i) (hr : 2*c (i+2) ≤ c i) : 2*c (j+2) ≤ c j := by
  apply le_of_mul_le_mul_left _ hi
  linarith only [mul_le_mul_of_nonneg_right hr (h.nn j),h.inward i j hij]

theorem right_sum (nn : ∀ j, 0 ≤ c j)
    (d : ∀ j, k ≤ j → 2 * c (j+2) ≤ c j) (n : ℕ) :
    ∑ i ∈ range n, c (k+i) ≤ 2 * (c k + c (k+1)) := by
  let b := fun i => c (k+i)
  have e : (∑ i ∈ range (2+n), b i) = ∑ i ∈ range (n+2), b i := by rw [Nat.add_comm]
  rw [sum_range_add, sum_range_add] at e
  have h : 2 * ∑ j ∈ range n, b (2+j) ≤ ∑ j ∈ range n, b j := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun j _ => ?_
    simp only [b, Nat.add_comm 2 j]
    exact d (k+j) (by omega)
  have y : 0 ≤ ∑ i ∈ range 2, b (n+i) := sum_nonneg fun _ _ => nn _
  have l : ∑ i ∈ range 2, b i = c k + c (k+1) := by simp [b,sum_range_succ]
  change ∑ i ∈ range n, b i ≤ _
  linarith only [e,h,y,l]

theorem left_sum (nn : ∀ j, 0 ≤ c j)
    (d : ∀ j, j < k → c j ≤ 2 * c (j+2)) :
    ∑ i ∈ range (k+2), c i ≤ (2^(k+1)-1) * (c k + c (k+1)) := by
  induction k with
  | zero => norm_num [sum_range_succ]
  | succ k ih =>
    have a := ih (fun j hj => d _ (by omega))
    have hh := d k (by omega)
    have b : (1:ℝ) ≤ 2^(k+1) := one_le_pow₀ (by norm_num)
    rw [Nat.succ_add,sum_range_succ,pow_succ]
    linarith only [a,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr b),
      mul_nonneg (show (0:ℝ) ≤ 2^(k+1) by positivity) (nn (k+1))]

end
end TargetThinOrders

#print axioms TargetThinOrders.Shape.fall
#print axioms TargetThinOrders.right_sum
#print axioms TargetThinOrders.left_sum
