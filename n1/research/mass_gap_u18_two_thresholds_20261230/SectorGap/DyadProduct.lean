import SectorGap.DyadSum

/-!
# Bounding sparse weights by the geometric means

Only scalar inequalities are involved. Vanishing weights simply
omit the corresponding observation.
-/

noncomputable section
namespace SectorGap.Defect
open Finset Filter

theorem double_block {n : ℕ} {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
    (hn : 0 < n) {C : ℝ} (hc : 0 ≤ C)
    (first : (∏ i ∈ range n, a i) * (n : ℝ)^n ≤ C^n) :
    (∏ i ∈ range (n+n), a i) * (↑(n+n) : ℝ)^(n+n) ≤
      (C/2 + 2 * block a n)^(n+n) := by
  have second : (∏ i ∈ range n, a (n+i)) * (n : ℝ)^n ≤ (block a n)^n :=
    finite_product (fun i => ha (n+i)) hn
  have t : (0:ℝ) ≤ ∏ i ∈ range n, a (n+i) := prod_nonneg fun _ _ => (ha _).le
  have s := block_nonneg ha n
  have both := mul_le_mul first second (mul_nonneg t (by positivity)) (by positivity)
  have low : (0:ℝ) ≤ 4 * (C * block a n) := by positivity
  have bound : 4*(C * block a n) ≤ (C/2 + 2 * block a n)^2 := by
    nlinarith [sq_nonneg (C/2 - 2 * block a n)]
  rw [prod_range_add,Nat.cast_add,← two_mul,pow_add,pow_add,mul_pow]
  calc
    _ = 4^n * (((∏ i ∈ range n, a i) * (n : ℝ)^n) *
        ((∏ i ∈ range n, a (n+i)) * (n : ℝ)^n)) := by
      rw [show (4:ℝ)^n = 2^n * 2^n by rw [← mul_pow]; norm_num]
      ring
    _ ≤ 4^n * (C^n * (block a n)^n) := mul_le_mul_of_nonneg_left both (by positivity)
    _ = (4 * (C * block a n))^n := by rw [mul_pow,mul_pow]
    _ ≤ _ := (pow_le_pow_left₀ low bound n).trans_eq (by rw [sq,mul_pow])

theorem buffer_product {a : ℕ → ℝ} (ha : ∀ i, 0 < a i) (m : ℕ) :
    (∏ j ∈ range (size m), a j) * (size m : ℝ)^(size m) ≤ (buffer a m)^(size m) := by
  induction m with
  | zero => simp [size,buffer]
  | succ m ih =>
    rw [size_next,buffer]
    exact double_block ha (size_pos _) (buffer_nonneg ha m) ih

theorem root_le {n : ℕ} (hn : 1 ≤ n) {s K w b : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (h : s * w^n ≤ K * b^n) : w ≤ max 1 (K / s) * b := by
  have m : 1 ≤ max 1 (K / s) := le_max_left _ _
  have p := zero_lt_one.trans_le m
  apply le_of_pow_le_pow_left₀ (by omega : n ≠ 0) (mul_nonneg p.le hb)
  rw [mul_pow]
  have cost : K / s ≤ max 1 (K / s)^n :=
    (le_max_right _ _).trans (by simpa using pow_le_pow_right₀ m hn)
  apply le_trans _ (mul_le_mul_of_nonneg_right cost (pow_nonneg hb _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm]
  exact h

#print axioms SectorGap.Defect.double_block
#print axioms SectorGap.Defect.buffer_product
#print axioms SectorGap.Defect.root_le
end SectorGap.Defect
