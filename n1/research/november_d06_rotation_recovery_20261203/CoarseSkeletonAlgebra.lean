import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite arithmetic and scalar receipts for the coarse skeleton argument.
No Haar integration, conditional law, or continuum assertion is formalized. -/
open scoped BigOperators

namespace D06.CoarseSkeleton

theorem high_spin_rational :
    (31/32:ℝ)*(600/599) < 49/50 := by norm_num

theorem small_angle_taylor :
    (1:ℝ)-1/24+1/1920 < 31/32 := by norm_num

/-- The SU(2) highest-weight n character has weights n-2k, k=0,...,n. -/
theorem weights_sum_zero (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), ((n:ℝ)-2*(k:ℝ)) = 0 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        (∑ k ∈ Finset.range (n+1), ((n.succ:ℝ)-2*(k:ℝ))) =
        (∑ k ∈ Finset.range (n+1), ((n:ℝ)-2*(k:ℝ))) +
          (∑ _k ∈ Finset.range (n+1), (1:ℝ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Nat.cast_succ]
      ring
    rw [hshift, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Nat.cast_succ, zero_add, mul_one]
    ring

theorem weights_square_sum (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), ((n:ℝ)-2*(k:ℝ))^2 =
      (n:ℝ)*((n:ℝ)+1)*((n:ℝ)+2)/3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hshift :
        (∑ k ∈ Finset.range (n+1), ((n.succ:ℝ)-2*(k:ℝ))^2) =
        (∑ k ∈ Finset.range (n+1),
          (((n:ℝ)-2*(k:ℝ))^2+2*((n:ℝ)-2*(k:ℝ))+1)) := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Nat.cast_succ]
      ring
    rw [hshift, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      weights_sum_zero, ih, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    simp only [Nat.cast_succ, mul_zero, add_zero, mul_one]
    ring

theorem weights_square_mean (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), ((n:ℝ)-2*(k:ℝ))^2)/((n:ℝ)+1) =
      (n:ℝ)*((n:ℝ)+2)/3 := by
  rw [weights_square_sum]
  have h : 0 < (n:ℝ)+1 := by positivity
  field_simp [ne_of_gt h]

/-- Finite scalar telescope for successive unit-ball factors. -/
theorem product_telescope {ι : Type*} (s : Finset ι) (u v : ι → ℝ)
    (hu : ∀ i ∈ s, |u i| ≤ 1) (hv : ∀ i ∈ s, |v i| ≤ 1) :
    |(∏ i ∈ s, u i)-(∏ i ∈ s, v i)| ≤ ∑ i ∈ s, |u i-v i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hut : ∀ i ∈ s, |u i| ≤ 1 := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hvt : ∀ i ∈ s, |v i| ≤ 1 := fun i hi => hv i (Finset.mem_insert_of_mem hi)
    have hups : |∏ i ∈ s, v i| ≤ 1 := by
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _i ∈ s, (1:ℝ) := Finset.prod_le_prod₀ (fun i _ => abs_nonneg (v i)) hvt
        _ = _ := by simp
    have haa : |u a| ≤ 1 := hu a (Finset.mem_insert_self a s)
    have hii := ih hut hvt
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    calc
      _ = |u a*((∏ i ∈ s, u i)-(∏ i ∈ s, v i)) +
          (u a-v a)*(∏ i ∈ s, v i)| := by congr 1; ring
      _ ≤ |u a*((∏ i ∈ s, u i)-(∏ i ∈ s, v i))| +
          |(u a-v a)*(∏ i ∈ s, v i)| := abs_add_le _ _
      _ = |u a| * |(∏ i ∈ s, u i)-(∏ i ∈ s, v i)| +
          |u a-v a| * |∏ i ∈ s, v i| := by rw [abs_mul, abs_mul]
      _ ≤ 1*(∑ i ∈ s, |u i-v i|)+|u a-v a| * 1 := by
        apply add_le_add
        · exact mul_le_mul haa hii (abs_nonneg _) (by norm_num)
        · exact mul_le_mul_of_nonneg_left hups (abs_nonneg _)
      _ = _ := by ring

/-- Centered product comparison; neither independence nor centering is implicit. -/
theorem bounded_product_diff (u v x y S : ℝ) (hu : |u|≤S) (hy : |y|≤S) :
    |u*v-x*y| ≤ S*(|u-x|+|v-y|) := by
  calc
    _ = |u*(v-y)+(u-x)*y| := by congr 1; ring
    _ ≤ |u*(v-y)|+|(u-x)*y| := abs_add_le _ _
    _ = |u| * |v-y|+|u-x| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ S*|v-y|+|u-x| * S := add_le_add
      (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    _ = _ := by ring

theorem covariance_difference (A B u v x y S : ℝ) (hu : |u|≤S) (hy : |y|≤S) :
    |(A-u*v)-(B-x*y)| ≤ |A-B|+S*(|u-x|+|v-y|) := by
  calc
    _ = |(A-B)-(u*v-x*y)| := by congr 1; ring
    _ ≤ |A-B|+|u*v-x*y| := abs_sub _ _
    _ ≤ _ := add_le_add le_rfl (bounded_product_diff u v x y S hu hy)

#print axioms high_spin_rational
#print axioms small_angle_taylor
#print axioms weights_sum_zero
#print axioms weights_square_sum
#print axioms weights_square_mean
#print axioms product_telescope
#print axioms bounded_product_diff
#print axioms covariance_difference

end D06.CoarseSkeleton
