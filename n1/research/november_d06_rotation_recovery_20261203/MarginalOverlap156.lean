import Mathlib.MeasureTheory.Integral.Bochner.Set
import Lean.Elab.Tactic.Omega

open scoped BigOperators
namespace D06MarginalOverlap156

-- Finite mass contraction of the actual overlap, not just of a bare action.
theorem fiber_sum_min {I : Type*} [Fintype I] (p q : I → ℝ) :
    (∑ i, min (p i) (q i)) ≤ min (∑ i, p i) (∑ i, q i) := by
  apply le_min
  · exact Finset.sum_le_sum (fun i _ => min_le_left (p i) (q i))
  · exact Finset.sum_le_sum (fun i _ => min_le_right (p i) (q i))

-- The contraction is best possible when one is allowed to replace the entire
-- conditional law by that of the other density, holding its marginal fixed.
theorem common_fiber_exact {I : Type*} [Fintype I] (r : I → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hn : ∑ i, r i = 1) (p q : ℝ) :
    (∑ i, min (p * r i) (q * r i)) = min p q := by
  have hf (i : I) : min (p * r i) (q * r i) = min p q * r i := by
    rcases le_total p q with h | h
    · rw [min_eq_left (mul_le_mul_of_nonneg_right h (hr i)), min_eq_left h]
    · rw [min_eq_right (mul_le_mul_of_nonneg_right h (hr i)), min_eq_right h]
  simp only [hf, ← Finset.mul_sum, hn, mul_one]

-- Complement of the closed radius-one neighborhoods of two adjacent residues
-- has at least the indicated residue class (here +3 modulo 5).
theorem no_adjacency_two_residues (o w c : Int)
    (hw : w % 5 = (o+3) % 5)
    (hc : c % 5 = o % 5 ∨ c % 5 = (o+1) % 5) :
    ¬ (c-1 ≤ w ∧ w ≤ c+1) := by
  omega

#print axioms fiber_sum_min
#print axioms common_fiber_exact
#print axioms no_adjacency_two_residues
end D06MarginalOverlap156
