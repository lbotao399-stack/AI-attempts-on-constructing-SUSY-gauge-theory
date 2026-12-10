import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open scoped BigOperators

namespace MomentumFloor131
-- Finite Fourier inversion, taking real parts. w is normalized uniform Haar measure
-- (arbitrary probability weights suffice for the estimate).
theorem nearFourierMaximum {ι : Type*} [Fintype ι]
    (w φ c : ι → ℝ) (ε p0 pk : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hφ : ∀ i, -ε ≤ φ i) (hε : 0 ≤ ε)
    (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1)
    (hinv : p0 - pk = ∑ i, w i * (φ i * (1-c i))) :
    pk - 2*ε ≤ p0 := by
  have h : -(2*ε) ≤ ∑ i, w i * (φ i * (1-c i)) := by
    calc
      -(2*ε) = ∑ i, w i * (-(2*ε)) := by rw [← Finset.sum_mul, hs, one_mul]
      _ ≤ ∑ i, w i * (φ i * (1-c i)) := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i)
        calc
          -(2*ε) ≤ (-ε)*(1-c i) := by
            nlinarith only [mul_nonneg hε (show 0 ≤ 1+c i by linarith [(hc i).1])]
          _ ≤ φ i * (1-c i) := mul_le_mul_of_nonneg_right (hφ i) (sub_nonneg.mpr (hc i).2)
  linarith

-- Actual projected spectral sum power bound.
theorem spectralPower {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (L : ℝ) (n : ℕ)
    (hx : ∀ i, 0 ≤ x i) (hm : ∀ i, x i ≤ L) :
    (∑ i, (x i)^(n+1)) ≤ L^n * (∑ i, x i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hx i) (hm i) n) (hx i))

-- Finite arithmetic normalizes the upper power bound by the full spectral floor.
theorem ratioPower (L0 Lstar tr : ℝ) (n : ℕ)
    (hstar : 0 < Lstar) (trpos : 0 < tr)
    (q : ℝ) (h : q * Lstar^(n+1) ≤ L0^n * tr) :
    q * Lstar / tr ≤ (L0/Lstar)^n := by
  apply (div_le_iff₀ trpos).2
  rw [div_pow, div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos hstar n)).2
  rw [pow_succ] at h
  nlinarith only [h]

-- Exact antipodal cylinder transfer character factor, valid at every power n.
theorem antipodalPositive (s : ℝ) (hs : 0 ≤ s) (hs1 : s < 1)
    (n : ℕ) (hn : n ≠ 0) (σ : Fin 3 → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    0 < ∏ i, (1+s^n*σ i) := by
  apply Finset.prod_pos
  intro i hi
  rcases hσ i with h|h
  · rw [h, mul_one]
    positivity
  · rw [h, mul_neg_one]
    have hp : s^n < 1 := pow_lt_one₀ hs hs1 hn
    linarith

#print axioms nearFourierMaximum
#print axioms spectralPower
#print axioms ratioPower
#print axioms antipodalPositive
end MomentumFloor131
