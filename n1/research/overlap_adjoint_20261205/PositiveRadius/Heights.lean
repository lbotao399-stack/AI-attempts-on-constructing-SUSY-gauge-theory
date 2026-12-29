import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Finite estimates for variation before integration, and for the two
   degree ranges of heights.md. The measure inputs remain hypotheses. -/
noncomputable section
open Finset
namespace Overlap.PositiveRadius.Heights

variable {ι κ : Type*}

/-- Projected line estimates consume only one averaged squared row bound.
The weights of the probability measure are the squares of w. -/
theorem integrated_pair (s : Finset ι) (t : Finset κ) (w : ι → ℝ)
    (u v : ι → κ → ℝ) (m P H : ℝ)
    (hw : ∑ x ∈ s, w x ^ 2 = 1) (hm : 0 ≤ m) (hH : 0 ≤ H)
    (hu : m * (∑ x ∈ s, w x ^ 2 * ∑ c ∈ t, u x c ^ 2) ≤ P)
    (hv : ∀ x ∈ s, ∑ c ∈ t, v x c ^ 2 ≤ H) :
    m * (∑ x ∈ s, w x ^ 2 * ∑ c ∈ t, u x c * v x c) ^ 2 ≤ P * H := by
  have hav := sum_mul_sq_le_sq_mul_sq s w
    (fun x => w x * ∑ c ∈ t, u x c * v x c)
  rw [hw, one_mul] at hav
  simp only [← mul_assoc, ← sq] at hav
  have hrow : ∀ x ∈ s, (w x * ∑ c ∈ t, u x c * v x c)^2 ≤
      (w x ^ 2 * ∑ c ∈ t, u x c ^ 2) * H := by
    intro x hx
    rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (sum_mul_sq_le_sq_mul_sq t (u x) (v x)).trans
      (mul_le_mul_of_nonneg_left (hv x hx) (by positivity))
  have hsum := sum_le_sum hrow
  rw [← sum_mul] at hsum
  calc
    _ ≤ m * ((∑ x ∈ s, w x ^ 2 * ∑ c ∈ t, u x c ^ 2) * H) :=
      mul_le_mul_of_nonneg_left (hav.trans hsum) hm
    _ ≤ P * H := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu hH

/-- A nonfactorizing mask on all touched edges is allowed. -/
theorem masked_product [Fintype ι] [Fintype κ] [DecidableEq ι]
    (weight : ι → κ → ℝ) (mask : (ι → κ) → ℝ)
    (hw : ∀ i j, 0 ≤ weight i j) (hm : ∀ c, |mask c| ≤ 1) :
    (∑ c : ι → κ, |mask c| * ∏ i, weight i (c i)) ≤
    ∏ i, ∑ j, weight i j := by
  rw [Fintype.prod_sum (κ := fun _ : ι => κ)]
  apply sum_le_sum
  intro c _
  exact mul_le_of_le_one_left (prod_nonneg (fun i _ => hw i (c i))) (hm c)

/-- Stopping after p pairs with at least one of the k marked endpoints
in each pair leaves the indicated range of ordinary slots. -/
theorem stop_count (b k p i q r : ℕ)
    (hp : p ≤ k) (hslots : b + q = 2 * p + i + r)
    (hq : r ≤ q) (hk : i + k ≤ b) :
    b ≤ i + 2 * k ∧ 2 * p + i ≤ b + q ∧ (3 * k ≤ b → k ≤ i)
    ∧ (i = 0 → b ≤ 2 * k) ∧ i + k ≤ b := by
  refine ⟨by omega, by omega, ?_, ?_, hk⟩ <;> intro h <;> omega

/-- Power of the degree after bounding the partial matching and its remainder. -/
theorem matching_exponent (b i p q : ℝ) (hi : i ≤ b) (hp : 2*p + i ≤ b + q) :
    p + 9*i/10 ≤ 9*b/10 + q/2 := by linarith

/-- The small-degree range, with A and Y the positive logarithms in (2). -/
theorem short_range (A Y b k : ℝ) (ha : 0 ≤ A) (hy : 0 ≤ Y)
    (h : b ≤ 3*k) (hcap : 6000*k*Y ≤ A) :
    A/12000 ≤ A/3000 - b*Y/2 ∧ A/(2*10^9) ≤ A/12000 := by
  constructor
  · linarith [mul_le_mul_of_nonneg_right h hy]
  · linarith

/-- The remaining unassigned slots pay for all exposed pairs at large degree. -/
theorem long_range (A Y i k : ℝ) (ha : 0 ≤ A) (hk : 1 ≤ k)
    (hi : k ≤ i) (hy : Y ≤ A/4) :
    A/2 ≤ i*A - k*Y - A/4 := by
  nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ k by linarith),
    mul_le_mul_of_nonneg_right hi ha, mul_le_mul_of_nonneg_right hk ha]

#print axioms integrated_pair
#print axioms masked_product
#print axioms stop_count
#print axioms matching_exponent
#print axioms short_range
#print axioms long_range
end Overlap.PositiveRadius.Heights
