import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.GeomSum
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Keep the sum over trees inside the placement norm. The count has a
pointwise capacity bound and a different bound after summing placements. -/
open Finset

namespace XuGap.Sprint05

variable {X K : Type*} [Fintype X]

theorem count_square_bound (w f : X → ℝ) (b q a : ℝ) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ i, 0 ≤ f i) (hq : ∀ i, f i ≤ q) (hq0 : 0 ≤ q)
    (hm : ∑ i, w i * f i ≤ a) (ha : a * q ≤ b^2) :
    ∑ i, w i * f i ^ 2 ≤ b^2 := by
  calc
    _ ≤ ∑ i, (w i * f i) * q := by
      refine sum_le_sum fun i _ => ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hq i) (mul_nonneg (hw i) (hf i))
    _ ≤ _ := by rw [← sum_mul]; exact (mul_le_mul_of_nonneg_right hm hq0).trans ha

theorem scale_pair_bound (s : Finset K) (w : X → ℝ) (f : K → X → ℝ)
    (b : K → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : ∀ k ∈ s, 0 ≤ b k)
    (hs : ∀ k ∈ s, ∑ i, w i * f k i ^ 2 ≤ b k ^ 2) :
    (∑ i, w i * (∑ k ∈ s, f k i)^2) ≤ (∑ k ∈ s, b k)^2 := by
  have hpair (k : K) (hk : k ∈ s) (l : K) (hl : l ∈ s) :
      (∑ i, w i * (f k i * f l i)) ≤ b k * b l := by
    have h := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
      (r := fun i => w i * (f k i * f l i))
      (fun i _ => mul_nonneg (hw i) (sq_nonneg (f k i)))
      (fun i _ => mul_nonneg (hw i) (sq_nonneg (f l i))) (fun i _ => by ring)
    have ht := h.trans (mul_le_mul (hs k hk) (hs l hl)
      (sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)) (sq_nonneg _))
    rw [← mul_pow] at ht
    nlinarith [mul_nonneg (hb k hk) (hb l hl)]
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  rw [sum_comm]
  exact sum_le_sum (fun l hl => hpair l hl k hk)

theorem dyadic_capacity (h M : ℕ) :
    (∑ s ∈ range M, min ((2:ℝ)^s) ((2:ℝ)^(2*h) * (1/2:ℝ)^s)) ≤ 3 * 2^h := by
  have hfront : (∑ s ∈ range h, (2:ℝ)^s) = 2^h - 1 := by
    simpa only [show (2:ℝ) - 1 = 1 by norm_num, mul_one] using geom_sum_mul (2:ℝ) h
  have hback : (∑ s ∈ range M, (1/2:ℝ)^s) ≤ 2 := by
    have ht := geom_sum_mul (1/2:ℝ) M
    linarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) M]
  let g := fun s : ℕ => min ((2:ℝ)^s) ((2:ℝ)^(2*h) * (1/2:ℝ)^s)
  have hs : (∑ s ∈ range M, g s) ≤ ∑ s ∈ range (h+M), g s :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by
      intro i _ _
      unfold g
      positivity)
  rw [sum_range_add] at hs
  have h1 : (∑ s ∈ range h, g s) ≤ 2^h - 1 :=
    (sum_le_sum fun i _ => min_le_left _ _).trans_eq hfront
  have h2 : (∑ i ∈ range M, g (h+i)) ≤ 2^h * 2 := by
    calc
      _ ≤ ∑ i ∈ range M, (2:ℝ)^h * (1/2:ℝ)^i := by
        refine sum_le_sum fun i _ => (min_le_right _ _).trans_eq ?_
        rw [two_mul h, pow_add, pow_add, ← mul_assoc, mul_assoc _ ((2:ℝ)^h),
          ← mul_pow, show (2:ℝ)*(1/2) = 1 by norm_num, one_pow, mul_one]
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hback (by positivity)
  exact hs.trans (by linarith)

end XuGap.Sprint05

#print axioms XuGap.Sprint05.count_square_bound
#print axioms XuGap.Sprint05.scale_pair_bound
#print axioms XuGap.Sprint05.dyadic_capacity
