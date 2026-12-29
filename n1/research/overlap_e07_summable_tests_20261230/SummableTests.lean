import AssignmentTests
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Summable common tests with a separate supremum for every assignment

The analytic input is a common family of basis tests and a summable envelope.
The assignment sum is finite but there is no cardinality factor in the bound.
-/
noncomputable section
open Finset
namespace E07.Review

variable {A B U 𝕜 V : Type*} [NormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Infinite basis version of the assignment bound. The image of each admissible
test has a specified convergent expansion. No interchange of suprema with
infinite sums is assumed, even for an uncountable test class. -/
theorem assigned_sup (s : Finset A) (μ : A → B → V) (c : A → U → B → 𝕜)
    (f : A → U → V) (e h : B → ℝ) (he : ∀ j, 0 ≤ e j)
    (hc : ∀ i ∈ s, ∀ u j, ‖c i u j‖ ≤ e j)
    (hh : ∀ j, ∑ i ∈ s, ‖μ i j‖ ≤ h j)
    (hs : Summable fun j => e j * h j)
    (hf : ∀ i ∈ s, ∀ u, HasSum (fun j => c i u j • μ i j) (f i u)) :
    ∑ i ∈ s, sSup (Set.range (fun u => ‖f i u‖)) ≤ ∑' j, e j * h j := by
  have row : ∀ i ∈ s, Summable (fun j => e j * ‖μ i j‖) := by
    intro i hi
    refine Summable.of_norm_bounded _ hs fun j => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (he _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left
      ((single_le_sum (fun k _ => norm_nonneg (μ k j)) hi).trans (hh j)) (he j)
  calc
    _ ≤ ∑ i ∈ s, ∑' j, e j * ‖μ i j‖ := by
      refine sum_le_sum fun i hi => Real.sSup_le ?_ (tsum_nonneg fun j =>
        mul_nonneg (he j) (norm_nonneg _))
      rintro _ ⟨u,rfl⟩
      have bound (j : B) : ‖c i u j • μ i j‖ ≤ e j * ‖μ i j‖ := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hc i hi u j) (norm_nonneg _)
      have habs : Summable (fun j => ‖c i u j • μ i j‖) :=
        Summable.of_norm_bounded _ (row i hi) fun j => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact bound j
      change ‖f i u‖ ≤ _
      rw [← (hf i hi u).tsum_eq]
      exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum bound (row i hi))
    _ = ∑' j, ∑ i ∈ s, e j * ‖μ i j‖ := (Summable.tsum_finsetSum row).symm
    _ ≤ _ := by
      refine (summable_sum row).tsum_le_tsum (fun j => ?_) hs
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hh j) (he j)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- A common estimate before choosing the tests implies the estimate for the
sum of the separate suprema. The number of assignments may vary with the cutoff. -/
theorem common_to_assigned (s : Finset A) (T : A → X →L[𝕜] V)
    (ψ : B → X) (f : U → X) (c : U → B → 𝕜)
    (e : B → ℝ) (b : ℝ)
    (common : ∀ x : X, ∑ i ∈ s, ‖T i x‖ ≤ b * ‖x‖)
    (basis : ∀ u, HasSum (fun j => c u j • ψ j) (f u))
    (he : ∀ j, 0 ≤ e j) (hc : ∀ u j, ‖c u j‖ ≤ e j)
    (hs : Summable fun j => e j * ‖ψ j‖) :
    ∑ i ∈ s, sSup (Set.range (fun u => ‖T i (f u)‖)) ≤ b * ∑' j, e j * ‖ψ j‖ := by
  have scale : (fun j => e j * (b * ‖ψ j‖)) = (fun j => b * (e j * ‖ψ j‖)) := by
    funext j
    exact mul_left_comm _ _ _
  have total : Summable (fun j => e j * (b * ‖ψ j‖)) := by
    rw [scale]
    exact hs.mul_left _
  have pass (i : A) (_ : i ∈ s) (u : U) :
      HasSum (fun j => c u j • T i (ψ j)) (T i (f u)) := by
    simpa using (T i).hasSum (basis u)
  have out := assigned_sup s (fun i j => T i (ψ j)) (fun _ => c)
    (fun i u => T i (f u)) e (fun j => b * ‖ψ j‖) he (fun _ _ => hc)
    (fun j => common (ψ j)) total pass
  rw [scale, hs.tsum_mul_left] at out
  exact out

#print axioms E07.Review.assigned_sup
#print axioms E07.Review.common_to_assigned
end E07.Review
