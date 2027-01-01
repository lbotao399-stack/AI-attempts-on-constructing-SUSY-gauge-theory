import OddVacuum.Balance

/-! The lower orders contribute a finite geometric price. All opposite-parity coefficients vanish. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
namespace OddVacuum

open Finset

variable {a : ℕ → ℝ} {r : ℕ}

theorem two_more (a : ℕ → ℝ) (z : ∀ j, a (2*j) = 0) (l : ℕ) :
    (∑ i ∈ range (2*(l+1)+1), a i) = (∑ i ∈ range (2*l+1), a i) + a (2*l+1) := by
  rw [sum_range_succ, z, add_zero,
      show 2*(l+1) = 2*l+1+1 by omega,sum_range_succ]

theorem low_price (a : ℕ → ℝ) (z : ∀ j, a (2*j) = 0)
    (r : ℕ) (b : ∀ i, i < r → a (2*i+1) ≤ 2 * a (2*(i+1)+1)) :
    (∑ i ∈ range (2*r+1), a i) + 2 * a (2*r+1) ≤ (2:ℝ)^(r+1) * a (2*r+1) := by
  induction r with
  | zero =>
    have t : a 0 = 0 := z 0
    simp [t]
  | succ r ih =>
    rw [two_more _ z]
    have g := ih fun i e => b i (by omega)
    have h := b r (by omega)
    have u : (0:ℝ) ≤ 2^(r+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [pow_succ _ (r+1)]
    linear_combination g + (2^(r+1)-1) * h

end OddVacuum

#print axioms OddVacuum.two_more
#print axioms OddVacuum.low_price
