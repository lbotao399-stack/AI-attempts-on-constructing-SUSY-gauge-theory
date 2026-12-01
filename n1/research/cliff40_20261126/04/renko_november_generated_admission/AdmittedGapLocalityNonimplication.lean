import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace AdmittedGapLocalityNonimplication

theorem perturb_bound (α K ε : ℝ) (_ha : 0 ≤ α) (_hK : 0 ≤ K)
    (he : 0 ≤ ε) (h1 : α*K ≤ 1/4) (h2 : α*K^2 ≤ ε/2) :
    α*K^2/(1-α*K) ≤ 2*ε/3 := by
  have hpos : 0 < 1-α*K := by linarith
  apply (div_le_iff₀ hpos).2
  nlinarith [mul_le_mul_of_nonneg_left h1 he]

theorem opposite_sign (x a : ℝ) (ha : 0 ≤ a) :
    a ≤ max |x+a| |x-a| := by
  by_cases hx : 0 ≤ x
  · have h : 0 ≤ x+a := add_nonneg hx ha
    rw [abs_of_nonneg h]
    exact le_trans (by linarith) (le_max_left _ _)
  · have h : x-a ≤ 0 := by linarith
    rw [abs_of_nonpos h]
    exact le_trans (by linarith) (le_max_right _ _)

theorem admitted_slack (b d γ ε : ℝ) (h1 : b ≤ γ/8)
    (h2 : d ≤ ε) (h3 : ε ≤ 3*γ/8) : b+d ≤ γ/2 := by linarith

theorem cover_bound (c d v κ : ℝ) (_hv : 0 < v) (hk : 0 < κ)
    (h : d/v ≤ c) :
    Real.exp (-κ*c) ≤ Real.exp (-κ*(d/v)) := by
  apply Real.exp_monotone
  nlinarith [mul_le_mul_of_nonneg_left h hk.le]

theorem positive_price (α d H : ℝ) (_hα : 0 < α) (_hd : 0 < d)
    (hH : H < α*d) : ¬ α*d ≤ H := not_le_of_gt hH

#print axioms perturb_bound
#print axioms opposite_sign
#print axioms admitted_slack
#print axioms cover_bound
#print axioms positive_price
end AdmittedGapLocalityNonimplication
