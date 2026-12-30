import SectorGap.DefectGrowth

/-!
# A dyadic product inequality for a summable nonnegative sequence

Use a recursive upper bound for n times the geometric mean at
n = 2^m. This avoids all real powers. The coefficient 1/2 in the
recursion leaves a summable bound after summing over m.
-/

noncomputable section
namespace SectorGap.Defect
open Finset

def size (m : ℕ) : ℕ := 2^m

theorem size_pos (m) : 0 < size m := by unfold size; positivity

theorem size_next (m) : size (m+1) = size m + size m := by
  unfold size
  rw [pow_succ,Nat.mul_two]

def block (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, a (n+i)

def buffer (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => a 0
  | m+1 => buffer a m / 2 + 2 * block a (size m)

variable {a : ℕ → ℝ} (ha : ∀ i, 0 < a i)
include ha

theorem finite_product {n : ℕ} (hn : 0 < n) :
    (∏ j ∈ range n, a j) * (n : ℝ)^n ≤ (∑ j ∈ range n, a j)^n := by
  let s := ∑ j ∈ range n, a j
  have hs : 0 < s := sum_pos (fun j _ => ha j) (nonempty_range_iff.mpr hn.ne')
  have bound : ∑ j ∈ range n, a j * ((n : ℝ) / s) ≤ n := by
    rw [← sum_mul]
    change s * (_ / s) ≤ _
    exact le_of_eq (by field_simp)
  have p := product_one n _ (fun j => mul_nonneg (ha j).le (by positivity)) bound
  rw [prod_mul_distrib,prod_const,card_range,div_pow,← mul_div_assoc,
    div_le_one (pow_pos hs n)] at p
  exact p

theorem block_nonneg (n) : 0 ≤ block a n :=
  sum_nonneg (fun i _ => (ha (n+i)).le)

theorem buffer_nonneg (m) : 0 ≤ buffer a m := by
  induction m with
  | zero => exact (ha 0).le
  | succ m ih =>
    have h := block_nonneg ha (size m)
    rw [buffer]
    positivity

theorem buffer_sum (m : ℕ) :
    (∑ j ∈ range m, buffer a j) + 2 * buffer a m ≤ 4 * ∑ i ∈ range (size m), a i := by
  induction m with
  | zero =>
    simp only [size,pow_zero,buffer,range_zero,sum_empty,sum_range_one]
    linarith [ha 0]
  | succ m ih =>
    rw [sum_range_succ,buffer,size_next,sum_range_add]
    unfold block
    linarith

theorem buffer_summable {B : ℝ} (h : ∀ n, ∑ i ∈ range n, a i ≤ B) :
    Summable (buffer a) := by
  apply summable_of_sum_range_le (buffer_nonneg ha) (c := 4*B)
  intro m
  linarith [buffer_nonneg ha m,buffer_sum ha m,h (size m)]

#print axioms SectorGap.Defect.size_pos
#print axioms SectorGap.Defect.size_next
#print axioms SectorGap.Defect.finite_product
#print axioms SectorGap.Defect.block_nonneg
#print axioms SectorGap.Defect.buffer_nonneg
#print axioms SectorGap.Defect.buffer_sum
#print axioms SectorGap.Defect.buffer_summable
end SectorGap.Defect
