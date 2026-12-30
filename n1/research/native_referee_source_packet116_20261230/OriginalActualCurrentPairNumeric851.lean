import Mathlib
namespace XuGap.ActualCurrentPairNumeric851
open scoped BigOperators
noncomputable section
abbrev Coord := Fin 4
def remainder (k : ℂ) (A B dF : Coord → ℂ) : Coord → ℂ :=
  fun i => B i - (dF i - A i) / k
def correction (k : ℂ) (dA dR : Coord → Coord → ℂ) : Coord → Coord → ℂ :=
  fun i j => dA i j / k + k / (k^2-1) * dR j i + 1 / (k^2-1) * dR i j
theorem actualPairBicontraction (k : ℂ) (hk : k ≠ 0) (hk2 : k^2-1 ≠ 0)
    (p A B dF : Coord → ℂ) (dA dR : Coord → Coord → ℂ)
    (hEA : ∀ j, ∑ i, p i * dA i j = k * A j)
    (hDF : ∀ i, ∑ j, p j * dA i j = dF i - A i)
    (hER : ∀ j, ∑ i, p i * dR i j = k * remainder k A B dF j)
    (hDR : ∀ j, ∑ i, p i * dR j i = - remainder k A B dF j) :
    (∀ j, ∑ i, p i * correction k dA dR i j = A j) ∧
    (∀ i, ∑ j, p j * correction k dA dR i j = B i) := by
  constructor
  · intro j
    simp only [correction, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ i, p i * (dA i j / k)) = (∑ i, p i * dA i j) / k := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have h2 : (∑ i, p i * (k / (k^2-1) * dR j i)) =
        k / (k^2-1) * (∑ i, p i * dR j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have h3 : (∑ i, p i * (1 / (k^2-1) * dR i j)) =
        1 / (k^2-1) * (∑ i, p i * dR i j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h1,h2,h3,hEA,hDR,hER]
    (field_simp; ring)
  · intro i
    simp only [correction, mul_add, Finset.sum_add_distrib]
    have h1 : (∑ j, p j * (dA i j / k)) = (∑ j, p j * dA i j) / k := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have h2 : (∑ j, p j * (k / (k^2-1) * dR j i)) =
        k / (k^2-1) * (∑ j, p j * dR j i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    have h3 : (∑ j, p j * (1 / (k^2-1) * dR i j)) =
        1 / (k^2-1) * (∑ j, p j * dR i j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [h1,h2,h3,hDF,hER,hDR]
    unfold remainder
    (field_simp; ring)
end
end XuGap.ActualCurrentPairNumeric851
#print axioms XuGap.ActualCurrentPairNumeric851.actualPairBicontraction
