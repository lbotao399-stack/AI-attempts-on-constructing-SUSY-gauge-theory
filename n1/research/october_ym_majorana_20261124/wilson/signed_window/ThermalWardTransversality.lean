-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped BigOperators
namespace Wilson.ThermalWard

/-- Finite transfer spectral representation of the central-difference determinant.
The first two row weights already include their opposite time exponentials. -/
theorem central_difference_expansion {ι : Type*} (s : Finset ι)
    (p n v : ι → ℝ) :
    ((∑ i ∈ s, p i) - (∑ i ∈ s, n i)) *
        (-(∑ i ∈ s, p i * v i) - (∑ i ∈ s, n i * v i)) -
      ((∑ i ∈ s, p i) + (∑ i ∈ s, n i)) *
        (-(∑ i ∈ s, p i * v i) + (∑ i ∈ s, n i * v i)) =
      ∑ i ∈ s, ∑ j ∈ s, (p i * n j - n i * p j) * (v i - v j) := by
  have expand (a b : ι → ℝ) :
      (∑ i ∈ s, ∑ j ∈ s, a i * b j * (v i - v j)) =
        (∑ i ∈ s, a i * v i) * (∑ j ∈ s, b j) -
          (∑ i ∈ s, a i) * (∑ j ∈ s, b j * v j) := by
    have product (f g : ι → ℝ) :
        (∑ i ∈ s, f i) * (∑ j ∈ s, g j) = ∑ i ∈ s, ∑ j ∈ s, f i * g j := by
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [product, product, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [expand p n, expand n p]
  ring

/-- The monotone exponential and hyperbolic sine give a positive pair weight. -/
theorem spectral_pair_pos {u x y : ℝ} (hu : 0 < u) (hxy : x ≠ y) :
    0 < (Real.exp (u*x) * Real.exp (-(u*y)) -
           Real.exp (-(u*x)) * Real.exp (u*y)) * (Real.sinh x - Real.sinh y) := by
  rw [← Real.exp_add, ← Real.exp_add]
  rcases lt_or_gt_of_ne hxy with h | h
  · apply mul_pos_of_neg_of_neg
    · apply sub_neg.mpr
      apply Real.exp_lt_exp.mpr
      nlinarith [mul_pos hu (sub_pos.mpr h)]
    · exact sub_neg.mpr (Real.sinh_lt_sinh.mpr h)
  · apply mul_pos
    · apply sub_pos.mpr
      apply Real.exp_lt_exp.mpr
      nlinarith [mul_pos hu (sub_pos.mpr h)]
    · exact sub_pos.mpr (Real.sinh_lt_sinh.mpr h)

/-- A specified pair gives a strictly positive lower bound independent of
how many further transitions are included in the sum. -/
theorem two_frequencies {ι : Type*} (s : Finset ι) (a E : ι → ℝ)
    {u : ℝ} (hu : 0 < u) (ha : ∀ i ∈ s, 0 ≤ a i) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) (ai : 0 < a i) (aj : 0 < a j) (hne : E i ≠ E j) :
    let w := fun k l => (a k * a l) *
      ((Real.exp (u*E k) * Real.exp (-(u*E l)) -
        Real.exp (-(u*E k)) * Real.exp (u*E l)) * (Real.sinh (E k) - Real.sinh (E l)))
    0 < w i j ∧ w i j ≤ ∑ k ∈ s, ∑ l ∈ s, w k l := by
  dsimp only
  constructor
  · exact mul_pos (mul_pos ai aj) (spectral_pair_pos hu hne)
  · have nn (k : ι) (hk : k ∈ s) (l : ι) (hl : l ∈ s) :
        0 ≤ (a k * a l) * ((Real.exp (u*E k) * Real.exp (-(u*E l)) -
          Real.exp (-(u*E k)) * Real.exp (u*E l)) * (Real.sinh (E k) - Real.sinh (E l))) := by
      by_cases e : E k = E l
      · simp [e]
      · exact mul_nonneg (mul_nonneg (ha k hk) (ha l hl)) (spectral_pair_pos hu e).le
    exact (Finset.single_le_sum (nn i hi) hj).trans
      (Finset.single_le_sum (fun k hk => Finset.sum_nonneg (nn k hk)) hi)

end Wilson.ThermalWard

#print axioms Wilson.ThermalWard.central_difference_expansion
#print axioms Wilson.ThermalWard.spectral_pair_pos
#print axioms Wilson.ThermalWard.two_frequencies
