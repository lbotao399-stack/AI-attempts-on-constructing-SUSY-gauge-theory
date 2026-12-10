import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace MomentumFloorReview131

-- Uniform approximate maximum implies uniform lower floor, even if the
-- comparison only concerns the mean of a momentum and inverse momentum.
theorem averagedFloor {ι : Type*} [Fintype ι] 
    (p : ι → ℝ) (e p0 : ℝ)
    (hs : ∑ i, p i = 1)
    (hc : ∀ i, p i ≤ p0 + 2*e)
    (hsmall : 4 * (Fintype.card ι : ℝ) * e ≤ 1) :
    1 ≤ 2 * (Fintype.card ι : ℝ) * p0 := by
  have h : 1 ≤ (Fintype.card ι : ℝ) * (p0 + 2*e) := by
    calc
      1 = ∑ i, p i := hs.symm
      _ ≤ ∑ _ : ι, (p0 + 2*e) := Finset.sum_le_sum (fun i _ => hc i)
      _ = _ := by simp
  linarith

#print axioms averagedFloor
end MomentumFloorReview131
