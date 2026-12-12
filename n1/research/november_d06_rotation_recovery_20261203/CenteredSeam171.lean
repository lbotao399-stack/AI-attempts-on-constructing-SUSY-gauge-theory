import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Exact linear-algebra and scalar certificates for R171. No covariance decay is proved. -/
namespace D06CenteredSeam171
open Module
open scoped BigOperators

theorem rank_intersection_cost
    {K E F : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] [AddCommGroup F] [Module K F]
    (T : E →ₗ[K] F) (S : Submodule K E) :
    finrank K S ≤ finrank K (S ⊓ T.ker : Submodule K E) + finrank K T.range := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq S T.ker
  have h₂ := T.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_le (S ⊔ T.ker)
  omega

theorem paired_rank_half (n n' : ℕ)
    (h₁ : 2*n ≤ 2*n' + 8) (h₂ : 2*n' ≤ 2*n + 8) :
    n ≤ n' + 4 ∧ n' ≤ n + 4 := by omega

theorem symmetric_hinge_tent (x t j : ℚ) (hj : 0 ≤ j) :
    max x (t+j) + max x (t-j) - 2*max x t = max 0 (j-|x-t|) := by
  rcases le_total t x with h | h
  · rw [max_eq_left (show t-j ≤ x by linarith), max_eq_left h, abs_of_nonneg (by linarith)]
    by_cases h' : x ≤ t+j
    · rw [max_eq_right h', max_eq_right (show 0 ≤ j-(x-t) by linarith)]
      ring
    · rw [max_eq_left (le_of_not_ge h'), max_eq_left (show j-(x-t) ≤ 0 by linarith)]
      ring
  · rw [max_eq_right (show x ≤ t+j by linarith), max_eq_right h, abs_of_nonpos (by linarith)]
    by_cases h' : x ≤ t-j
    · rw [max_eq_right h', max_eq_left (show j - -(x-t) ≤ 0 by linarith)]
      ring
    · rw [max_eq_left (le_of_not_ge h'), max_eq_right (show 0 ≤ j - -(x-t) by linarith)]
      ring

theorem angular_zero_sum {ι : Type*} (S : Finset ι) (w m : ι → ℚ) (c : ℚ)
    (h : ∑ i ∈ S, w i = 0) :
    (∑ i ∈ S, w i * (m i - c)) = ∑ i ∈ S, w i * m i := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul, sub_zero]

theorem poisson_reparam (r y : ℚ) (hr : r ≠ 0)
    (_hd : 1-2*r*y+r^2 ≠ 0) :
    ((1-r)^2/(4*r))/(((1-r)^2/(4*r))+(1-y)/2) =
    (1-r)^2/(1-2*r*y+r^2) := by
  have he : ((1-r)^2/(4*r))+(1-y)/2 = (1-2*r*y+r^2)/(4*r) := by
    field_simp [hr]
    ring
  rw [he]
  field_simp [hr, _hd]

theorem flat_seam_minimum (x : ℚ) (hx : 0 < x) :
    2*x < 8*x + 12*x^2 := by
  nlinarith [sq_nonneg x]

theorem low_smoothing_product_step (a b A B q : ℚ)
    (hb : 0 ≤ b) (hb3 : b ≤ 3/4) (hA : 0 ≤ A) (hA1 : A ≤ 1)
    (hq : 0 ≤ q) (hinc : b-a ≤ q) (hprev : B-A ≤ 4*q) :
    b*B-a*A ≤ 4*q := by
  have h₁ : b*(B-A) ≤ (3/4)*(4*q) := by
    calc
      _ ≤ b*(4*q) := mul_le_mul_of_nonneg_left hprev hb
      _ ≤ _ := mul_le_mul_of_nonneg_right hb3 (by linarith)
  have h₂ : (b-a)*A ≤ q := by
    calc
      _ ≤ q*A := mul_le_mul_of_nonneg_right hinc hA
      _ ≤ q*1 := mul_le_mul_of_nonneg_left hA1 hq
      _ = q := mul_one q
  have h₃ : b*B-a*A = b*(B-A)+(b-a)*A := by ring
  linarith

#print axioms low_smoothing_product_step
#print axioms rank_intersection_cost
#print axioms paired_rank_half
#print axioms symmetric_hinge_tent
#print axioms angular_zero_sum
#print axioms poisson_reparam
#print axioms flat_seam_minimum
end D06CenteredSeam171
