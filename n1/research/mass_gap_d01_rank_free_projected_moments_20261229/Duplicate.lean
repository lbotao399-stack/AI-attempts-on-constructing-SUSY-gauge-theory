import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Moments
set_option maxHeartbeats 1000000

/-!
Two independent copies of the paired roster. For each choice of
their representatives, one nonnegative term of the variation
identity puts the first copy on one side and the second on the
other. This proves the trace bound in the useful direction.
-/

variable {ι κ ρ : Type*}

theorem two_rosters (s : Finset ι) (t : Finset κ) (p : ι → ℝ)
    (w : ι → ι → κ → ℝ)
    (one_split : ∀ i ∈ s, ∀ j ∈ s, p i * p j ≤ ∑ e ∈ t, w i j e ^ 2) :
    (∑ i ∈ s, p i) ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ e ∈ t, w i j e ^ 2 := by
  rw [sq, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (one_split i hi)

theorem trace_from_words (s : Finset ι) (t : Finset κ) (p : ι → ℝ)
    (w : ι → ι → κ → ℝ) (q T : ℝ) (m : ℕ) (pos : 0 ≤ T)
    (split : ∀ i ∈ s, ∀ j ∈ s, p i * p j ≤ ∑ e ∈ t, w i j e ^ 2)
    (norm : (q ^ m) ^ 2 * (∑ i ∈ s, ∑ j ∈ s, ∑ e ∈ t, w i j e ^ 2) ≤ T ^ 2) :
    q ^ m * ∑ i ∈ s, p i ≤ T := by
  have h := (mul_le_mul_of_nonneg_left (two_rosters s t p w split)
    (sq_nonneg (q ^ m))).trans norm
  rw [← mul_pow] at h
  by_contra! hh
  nlinarith

/-- Apply the previous theorem before paying for the second
    distinguished coordinate. Its cost is outside the roster sum. -/
theorem second_coordinate (s : Finset ι) (t : Finset κ) (u : Finset ρ)
    (p : ι → ℝ) (w : ι → ι → κ → ℝ) (z : ι → ι → κ → ρ → ℝ)
    {C q T : ℝ} (m : ℕ) (hc : 0 ≤ C) (ht : 0 ≤ T)
    (split : ∀ i ∈ s, ∀ j ∈ s, p i * p j ≤ ∑ e ∈ t, w i j e ^ 2)
    (contract : ∀ i ∈ s, ∀ j ∈ s, ∀ e ∈ t,
      w i j e ^ 2 ≤ C ^ 2 * ∑ r ∈ u, z i j e r ^ 2)
    (norm : (q ^ m) ^ 2 * (∑ i ∈ s, ∑ j ∈ s, ∑ e ∈ t, ∑ r ∈ u, z i j e r ^ 2)
      ≤ T ^ 2) :
    q ^ m * ∑ i ∈ s, p i ≤ C * T := by
  apply trace_from_words s t p w q _ m (mul_nonneg hc ht) split
  have h : (∑ i ∈ s, ∑ j ∈ s, ∑ e ∈ t, w i j e ^ 2) ≤
      C ^ 2 * ∑ i ∈ s, ∑ j ∈ s, ∑ e ∈ t, ∑ r ∈ u, z i j e r ^ 2 := by
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
      Finset.sum_le_sum fun e he ↦ by
        simpa only [Finset.mul_sum] using contract i hi j hj e he
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left norm (sq_nonneg C)

#print axioms Overlap.Moments.two_rosters
#print axioms Overlap.Moments.trace_from_words
#print axioms Overlap.Moments.second_coordinate

end Overlap.Moments
