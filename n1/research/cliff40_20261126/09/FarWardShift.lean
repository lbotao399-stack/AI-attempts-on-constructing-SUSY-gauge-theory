import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
namespace FarWardShift
open scoped BigOperators

/-- Coefficient-summed operator envelope of grouped powers. The body
and positive-degree perturbations are bounded before expansion. -/
theorem grouped_power {R : Type*} [Ring R] (N : R → ℝ)
    (hN : ∀ x, 0 ≤ N x)
    (h1 : N 1 ≤ 1) (hadd : ∀ x y, N (x+y) ≤ N x + N y)
    (hmul : ∀ x y, N (x*y) ≤ N x * N y)
    (A E : R) (r eps : ℝ) (hr : N A ≤ r) (he : N E ≤ eps) :
    ∀ k : ℕ, N ((A+E)^k) ≤ (r+eps)^k := by
  have h0 : 0 ≤ r+eps := add_nonneg ((hN A).trans hr) ((hN E).trans he)
  have hAE : N (A+E) ≤ r+eps := (hadd A E).trans (add_le_add hr he)
  intro k
  induction k with
  | zero => simpa using h1
  | succ k ih =>
      rw [pow_succ, pow_succ]
      exact (hmul _ _).trans
        (mul_le_mul ih hAE (hN _) (pow_nonneg h0 _))

/-- A late fixed loss, not per-link fine hopping absolute convergence. -/
theorem grouped_reserve (r eps : ℝ) (hr : r < 1)
    (he : eps ≤ (1-r)/2) :
    r+eps ≤ (1+r)/2 ∧ (1+r)/2 < 1 := by constructor <;> linarith

/-- Inverse/principal covariance sup entry transfer: matrix multiplication
with a submultiplicative geometric weight. No interchange of sup and sum. -/
theorem weighted_product {ι κ σ : Type*}
    [Fintype κ] [Fintype σ]
    (u : ι → κ → ℝ) (v : κ → σ → ℝ)
    (w1 : ι → κ → ℝ) (w2 : κ → σ → ℝ) (w : ι → σ → ℝ)
    (A B : ℝ) (i : ι)
    (hu : ∀ i j, 0 ≤ u i j) (hv : ∀ j k, 0 ≤ v j k)
    (hw1 : ∀ i j, 0 ≤ w1 i j) (_hw2 : ∀ j k, 0 ≤ w2 j k)
    (hw : ∀ i j k, w i k ≤ w1 i j * w2 j k)
    (hA : ∑ j, w1 i j*u i j ≤ A)
    (hB : ∀ j, ∑ k, w2 j k*v j k ≤ B) (hB0 : 0 ≤ B) :
    (∑ k, w i k * ∑ j, u i j*v j k) ≤ A*B := by
  calc
    _ = ∑ k, ∑ j, w i k*(u i j*v j k) := by simp_rw [Finset.mul_sum]
    _ ≤ ∑ k, ∑ j, (w1 i j*u i j)*(w2 j k*v j k) := by
      apply Finset.sum_le_sum; intro k _
      apply Finset.sum_le_sum; intro j _
      calc
        _ ≤ (w1 i j*w2 j k)*(u i j*v j k) :=
          mul_le_mul_of_nonneg_right (hw i j k) (mul_nonneg (hu i j) (hv j k))
        _ = _ := by ring
    _ = ∑ j, (w1 i j*u i j)*∑ k, w2 j k*v j k := by
      rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
    _ ≤ ∑ j, (w1 i j*u i j)*B := by
      exact Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hB j) (mul_nonneg (hw1 i j) (hu i j)))
    _ ≤ A*B := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hA hB0

/-- Matching diagonal extraction is an absolute weighted coefficient
contraction, because every retained matched pair has weight at least one. -/
theorem diagonal_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ι → ℝ) (r : ι → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) (hr : ∀ i, 1 ≤ r i) :
    (∑ i, a i i) ≤ ∑ i, ∑ j, a i j * r i := by
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ a i i * r i := le_mul_of_one_le_right (ha i i) (hr i)
    _ ≤ ∑ j, a i j*r i := Finset.single_le_sum
      (f := fun j => a i j*r i)
      (fun j _ => mul_nonneg (ha i j) (zero_le_one.trans (hr i))) (Finset.mem_univ i)

/-- Pair sign triangular exponent; exact algebra for combining diagonal
matches across disjoint tagged components. -/
def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n + n

theorem tri_add (n m : ℕ) : tri (n+m) = tri n + tri m + n*m := by
  induction m with
  | zero => simp [tri]
  | succ m ih =>
    rw [Nat.add_succ, tri, tri, ih, Nat.mul_succ]
    omega

theorem diagonal_sign (n m : ℕ) :
    (-1:ℤ)^(tri (n+m)+n*m) = (-1:ℤ)^tri n * (-1:ℤ)^tri m := by
  rw [tri_add, show tri n + tri m + n*m + n*m = tri n + tri m + 2*(n*m) by omega]
  rw [pow_add,pow_add,pow_mul]
  norm_num

/-- Count geometric open words with all residues; a rooted marked position
costs a linear factor, not an exponential in block volume. -/
theorem open_root_sum {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1/2) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, (i+3:ℝ)*q^(i+1)) ≤ 8*q := by
  intro n
  have hA : ∀ k : ℕ, (∑ i ∈ Finset.range k, q^i) ≤ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero,pow_succ',← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left ih h0
      linarith
  have hB : ∀ k : ℕ, (∑ i ∈ Finset.range k, (i+3:ℝ)*q^i) ≤ 8 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have he : (∑ i ∈ Finset.range k, (↑(i+1)+3:ℝ)*q^(i+1)) =
          q*((∑ i ∈ Finset.range k, (i+3:ℝ)*q^i)+(∑ i ∈ Finset.range k,q^i)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        push_cast
        rw [pow_succ']
        ring
      rw [he]
      norm_num
      have hh := mul_le_mul_of_nonneg_left (add_le_add ih (hA k)) h0
      linarith
  simp_rw [pow_succ', show ∀ i : ℕ, (i+3:ℝ)*(q*q^i)=q*((i+3:ℝ)*q^i) by intro; ring,← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hB n) h0).trans_eq (mul_comm _ _)

#print axioms grouped_power
#print axioms grouped_reserve
#print axioms weighted_product
#print axioms diagonal_weight
#print axioms tri_add
#print axioms diagonal_sign
#print axioms open_root_sum
end FarWardShift
