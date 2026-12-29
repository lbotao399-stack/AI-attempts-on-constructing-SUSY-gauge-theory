import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
Sums over the resolved measured assignments. The distributional estimates,
choice of basis tests and summable envelope are inputs to these finite lemmas.
-/

namespace E07.Review
open Finset

variable {A B : Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The test weights can depend on both indices. The bound on a fixed
column is on the sum of its variations before selecting these weights. -/
theorem assigned_tests (s : Finset A) (t : Finset B)
    (μ : A → B → V) (c : A → B → ℝ) (e h : B → ℝ)
    (he : ∀ j ∈ t, 0 ≤ e j)
    (hc : ∀ i ∈ s, ∀ j ∈ t, |c i j| ≤ e j)
    (hh : ∀ j ∈ t, ∑ i ∈ s, ‖μ i j‖ ≤ h j) :
    ∑ i ∈ s, ‖∑ j ∈ t, c i j • μ i j‖ ≤ ∑ j ∈ t, e j * h j := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, e j * ‖μ i j‖ := by
      apply sum_le_sum
      intro i hi
      refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hc i hi j hj) (norm_nonneg _)
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun j hj => by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hh j hj) (he j hj)

omit [NormedSpace ℝ V] in
/-- An independent error on the physical list can be passed through
the discrete assignment sum at the price of its positive envelope. -/
theorem common_list (s : Finset A) (U W X : A → V) (a : A → ℝ)
    (δ ε K : ℝ) (hε : 0 ≤ ε)
    (hU : ∑ i ∈ s, ‖U i - W i‖ ≤ δ)
    (hW : ∀ i ∈ s, ‖W i - X i‖ ≤ a i * ε)
    (hK : ∑ i ∈ s, a i ≤ K) :
    ∑ i ∈ s, ‖U i - X i‖ ≤ δ + K * ε := by
  calc
    _ ≤ ∑ i ∈ s, (‖U i - W i‖ + a i * ε) := by
      apply sum_le_sum
      intro i hi
      rw [← sub_add_sub_cancel (U i) (W i) (X i)]
      refine (norm_add_le _ _).trans ?_
      exact add_le_add le_rfl (hW i hi)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul]
      exact add_le_add hU (mul_le_mul_of_nonneg_right hK hε)

/-- Original relative velocity, keeping the positive central derivative
on both parts of the current. -/
theorem original_residual (b f g sharp flat S : V) (q r : ℝ)
    (hb : b - f + g = r • sharp)
    (hg : q • g - f = sharp + flat - S) :
    b + (1-r) • sharp + flat = S + (q-1) • g := by
  have hs : S = sharp + flat - (q • g - f) := by rw [hg]; abel
  rw [hs, sub_smul, sub_smul, one_smul, one_smul, ← hb]
  abel

/-- Retain the complete gauge equation through the change in velocity. -/
theorem calibrated_residual (b f g sharp flat S : V) (q r : ℝ)
    (hb : b - f + g = r • sharp)
    (hg : q • g - f = sharp + flat - S) :
    b + (1-r) • sharp + flat + (1-q) • g = S := by
  rw [original_residual b f g sharp flat S q r hb hg,
    sub_smul, sub_smul, one_smul]
  abel

/-- A bound on the signed sum alone cannot supply the column hypothesis. -/
theorem cancellation (t : ℝ) (ht : 0 < t) :
    |t + (-t)| < |t| + |-t| := by
  rw [add_neg_cancel, abs_zero, abs_neg, abs_of_pos ht]
  linarith

#print axioms E07.Review.assigned_tests
#print axioms E07.Review.common_list
#print axioms E07.Review.original_residual
#print axioms E07.Review.calibrated_residual
#print axioms E07.Review.cancellation

end E07.Review
