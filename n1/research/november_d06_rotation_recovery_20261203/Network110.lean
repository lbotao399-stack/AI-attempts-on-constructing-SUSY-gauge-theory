import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite components of sparse observation screening, not the Wilson measure
or the analytic path estimates. The free-group argument is separate. -/
namespace D06.Network110

/-- Left/right/inverse translations of a finite Haar frame preserve the
vanishing one-edge factor, even with a fixed noncentral argument. -/
theorem freeLeaf {G : Type*} [Fintype G] (f : G → ℝ) (s : G ≃ G)
    (c : ℝ) (h : ∑ x, f x = 0) : ∑ x, c * f (s x) = 0 := by
  rw [← Finset.mul_sum, Equiv.sum_comp s, h, mul_zero]

/-- The total size budget for the finite geometric tail after grouping
connected supports by size; does not assume independent polymers. -/
theorem tailBudget (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (g k : ℕ) :
    (∑ i ∈ Finset.range k, q^(g+i)) ≤ q^g / (1-q) := by
  apply (le_div_iff₀ (sub_pos.mpr hq')).2
  induction k with
  | zero => simp [pow_nonneg hq]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hx : (∑ i ∈ Finset.range k, q^(g+i)) * (1-q) =
        q^g - q^(g+k) := by
      clear ih
      induction k with
      | zero => simp
      | succ n hn =>
        rw [Finset.sum_range_succ, add_mul, hn, Nat.add_succ, pow_succ]
        ring
    rw [add_mul, hx]
    nlinarith [mul_nonneg (pow_nonneg hq (g+k)) hq]

/-- Positive product is the majorant summing arbitrary (even incompatible)
connected-component selections. Empty term isolated exactly. -/
theorem componentProduct {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (w : ι → ℝ) : ∏ i ∈ S, (1+w i) =
      ∑ A ∈ S.powerset, ∏ i ∈ A, w i := by
  simpa [add_comm] using (Finset.prod_one_add (f := w) S)

/-- Nonzero-word mod-M detection at bounded integer entry radius. -/
theorem modSeparation (x m : ℤ) (hx : |x| < m)
    (h : m ∣ x) : x = 0 := by
  by_contra hn
  have hh : m ≤ |x| := by
    have hh := Int.le_of_dvd (abs_pos.mpr hn) (show m ∣ |x| by
      rcases le_total 0 x with hp | hn
      · simpa [abs_of_nonneg hp] using h
      · simpa [abs_of_nonpos hn] using (dvd_neg.mpr h))
    exact hh
  omega

#print axioms freeLeaf
#print axioms tailBudget
#print axioms componentProduct
#print axioms modSeparation
end D06.Network110
