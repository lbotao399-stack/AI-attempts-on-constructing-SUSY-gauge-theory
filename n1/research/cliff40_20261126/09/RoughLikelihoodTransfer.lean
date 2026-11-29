import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace RoughLikelihoodTransfer

/-- Uniform compact likelihood bound controls the optional ratio atom. -/
theorem exp_ratio_atom (x K : ℝ) (_hK : 0 ≤ K) (hx : |x| ≤ K) :
    |Real.exp x - 1| ≤ Real.exp K - 1 := by
  have h1 : Real.exp x ≤ Real.exp K := Real.exp_le_exp.mpr (le_trans (le_abs_self x) hx)
  have h2 : Real.exp (-K) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith [neg_abs_le x])
  have h3 : 2 ≤ Real.exp K + Real.exp (-K) := by
    have a := Real.add_one_le_exp K
    have b := Real.add_one_le_exp (-K)
    linarith
  apply abs_le.mpr
  constructor <;> linarith

/-- The actual positive normalization lower bound is volume independent
when the likelihood ratio is uniformly bounded below. -/
theorem weighted_expectation_bounds {ι : Type*} (I : Finset ι)
    (p R : ι → ℝ) (l u : ℝ) (hp : ∀ i ∈ I, 0 ≤ p i)
    (hs : ∑ i ∈ I, p i = 1)
    (hR : ∀ i ∈ I, l ≤ R i ∧ R i ≤ u) :
    l ≤ ∑ i ∈ I, p i * R i ∧ (∑ i ∈ I, p i * R i) ≤ u := by
  constructor
  · calc
      l = (∑ i ∈ I, p i) * l := by rw [hs, one_mul]
      _ = ∑ i ∈ I, p i * l := Finset.sum_mul ..
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hR i hi).1 (hp i hi)
  · calc
      _ ≤ ∑ i ∈ I, p i * u := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hR i hi).2 (hp i hi)
      _ = (∑ i ∈ I, p i) * u := (Finset.sum_mul ..).symm
      _ = u := by rw [hs, one_mul]

/-- Auxiliary positive-grade contraction: no physical source radius is
changed when extracting a prescribed coefficient after this bound. -/
theorem positive_grade_shrink (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) : θ^n ≤ θ := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [pow_succ]
  exact mul_le_of_le_one_left h0 (pow_le_one₀ h0 h1)

/-- At a half-unit expansion norm, the anchored logarithm's geometric
majorant is at most one. -/
theorem log_majorant (q : ℝ) (_h0 : 0 ≤ q) (h1 : q ≤ 1/2) :
    q/(1-q) ≤ 1 := by
  have hp : 0 < 1-q := by linarith
  apply (div_le_iff₀ hp).2
  linarith

#print axioms exp_ratio_atom
#print axioms weighted_expectation_bounds
#print axioms positive_grade_shrink
#print axioms log_majorant
end RoughLikelihoodTransfer
