import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-! The finite part of the contact and centered-digit calculations. -/
namespace CompactGauge

/-- An intersection in a marked third must leave the successive terminal
thirds at this digit. Either direction of travel gives the same condition. -/
theorem vacant_third {b : ℕ}
    (digit : Fin b → Fin (b+1) → Fin 3)
    (hit : Fin b → Fin (b+1) → Prop)
    (exit_digit : ∀ i j, hit i j → digit i j ≠ 2)
    (previous : ∀ i j, hit i j → ∀ k, k < j → digit i k = 2) :
    ∃ j, ∀ i, ¬hit i j := by
  classical
  by_contra h
  have covered (j : Fin (b+1)) : ∃ i, hit i j := by
    by_contra hn
    exact h ⟨j, fun i hi => hn ⟨i, hi⟩⟩
  choose f hf using covered
  have inj : Function.Injective f := by
    intro j k hjk
    have hj : hit (f k) j := hjk ▸ hf j
    rcases lt_trichotomy j k with hjk' | hjk' | hjk'
    · exact (exit_digit _ _ hj (previous _ _ (hf k) j hjk')).elim
    · exact hjk'
    · exact (exit_digit _ _ (hf k) (previous _ _ hj k hjk')).elim
  have no := Fintype.card_le_of_injective f inj
  simp at no

variable {R : Type*} [CommRing R]

/-- Cancel arbitrary incident blocks in the even algebra. Overlap need
not be enumerated, and repeated labels use separate generators. -/
theorem incident_inverse {ι : Type*} (s : Finset ι) (v : ι → R)
    (sq : ∀ i ∈ s, v i * v i = 0) :
    (∏ i ∈ s, (1 - v i)) * (∏ i ∈ s, (1 + v i)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  calc
    _ = 1 - v i * v i := by ring
    _ = 1 := by rw [sq i hi, sub_zero]

/-- For the moment array c the inverse is the truncated geometric
series. The input is killed above degree n-1 by the labeled sources.
Both restoration and centering use one and the same inverse. -/
theorem mask_centering (c : R) (n : ℕ) (degree : (1 - c)^n = 0)
    (mask : R → R) (unit : mask 1 = 1) :
    let w := ∑ i ∈ Finset.range n, (1 - c)^i
    (∀ y : R, c * (w * y) = y) ∧ c * mask (w * c) = c := by
  have inverse : (∑ i ∈ Finset.range n, (1 - c)^i) * c = 1 := by
    have telescoping (m : ℕ) :
        (∑ i ∈ Finset.range m, (1 - c)^i) * c = 1 - (1 - c)^m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
        ring
    rw [telescoping n, degree, sub_zero]
  dsimp only
  constructor
  · intro y
    rw [← mul_assoc, mul_comm c, inverse, one_mul]
  · rw [inverse, unit, mul_one]

end CompactGauge
