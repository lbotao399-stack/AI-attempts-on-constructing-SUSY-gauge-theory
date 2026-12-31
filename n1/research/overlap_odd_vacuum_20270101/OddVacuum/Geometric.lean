import OddVacuum.Prefix

/-! A single coefficient controls the value of the tilted polynomial, independently of its degree. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators
namespace OddVacuum

open Finset

variable {a : ℕ → ℝ} {r : ℕ}

theorem high_price (a : ℕ → ℝ) (z : ∀ j, a (2*j) = 0)
    (r : ℕ) (b : ∀ i, r ≤ i → 2 * a (2*(i+1)+1) ≤ a (2*i+1)) (t : ℕ) :
    (∑ i ∈ range (2*(r+t)+1), a i) + 2 * a (2*(r+t)+1) ≤
      (∑ i ∈ range (2*r+1), a i) + 2 * a (2*r+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, two_more _ z]
    linear_combination ih + b (r+t) (by omega)

theorem sum_price (h : Stride a) (p : ∀ i, 0 ≤ a i) (z : ∀ j, a (2*j) = 0)
    (u : 0 < a (2*r+1)) (e : a (2*r+1) = 2 * a (2*r+1+2)) (d : ℕ) :
    (∑ i ∈ range d, a i) ≤ (2:ℝ)^(r+1) * a (2*r+1) := by
  have b : ∀ i, r ≤ i → 2 * a (2*(i+1)+1) ≤ a (2*i+1) := by
    intro i hi
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega]
    exact h.right u e (by omega) (by omega)
  have c : ∀ i, i < r → a (2*i+1) ≤ 2 * a (2*(i+1)+1) := by
    intro i hi
    rw [show 2*(i+1)+1 = 2*i+1+2 by omega]
    exact h.left u e (by omega) (by omega)
  refine le_trans ?_ ((high_price a z r b d).trans (low_price a z r c))
  refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by norm_num) (p _)))
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => p i

end OddVacuum

#print axioms OddVacuum.high_price
#print axioms OddVacuum.sum_price
