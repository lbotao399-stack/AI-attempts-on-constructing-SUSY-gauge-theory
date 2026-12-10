import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06R127Transverse
open scoped BigOperators

-- Translation covariance of a matrix entry inside a joint eigenspace.
theorem phase_veto (a z w : ℂ) (hz : z ≠ w) (h : z*a = a*w) : a=0 := by
  have : (z-w)*a=0 := by rw [sub_mul, h, mul_comm a w, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz)

-- The parity of the sum of integer momentum labels survives signed permutations
-- and arbitrary even-period wraps. This common congruence is not level repulsion.
theorem sign_mod2 (x e : ℤ) (he : e=1 ∨ e= -1) : (e*x-x)%2=0 := by
  rcases he with rfl|rfl
  · simp
  · simp; omega

theorem check_sum (a b c d e f n v : ℤ)
    (ht : (a+b+c - (d+e+f))%2=0) :
    (a + b + c - d - e - f + 2*n*v)%2=0 := by
  have h : 2*n*v = 2*(n*v) := by ring
  rw [h]; omega

-- At the twisted cut the unitary costs 1. Square root of the product of
-- the two normalized, doubled, *untwisted* half-roster prices.
theorem half_roster {q L R Z : ℝ} (k l : ℕ) (hq : 0 ≤ q)
    (hR : 0 ≤ R)
    (hl : L^2 ≤ q^(2*k)) (hr : R^2 ≤ q^(2*l)) (hz : |Z| ≤ L*R) :
    |Z| ≤ q^(k+l) := by
  have a : 0 ≤ q^k := pow_nonneg hq _
  have b : 0 ≤ q^l := pow_nonneg hq _
  rw [Nat.mul_comm 2 k,pow_mul] at hl
  rw [Nat.mul_comm 2 l,pow_mul] at hr
  rw [pow_add]
  exact hz.trans (mul_le_mul (by nlinarith : L≤q^k) (by nlinarith : R≤q^l) hR a)

theorem signed_screw_abs (L Z err : ℝ) (hL : 0 ≤ L) (h : |L-Z| ≤ err) :
    -err ≤ Z := by have ha := le_trans (le_abs_self (L-Z)) h; linarith

-- Fourier triangle with positive coefficients of total one. Each
-- characteristic may be as low as -eps, not exactly nonnegative.
theorem translate_dominates {α : Type*} (s : Finset α) (c φ t : α → ℝ)
    (eps : ℝ) (he : 0 ≤ eps) (hc : ∀ j∈s, 0 ≤ c j)
    (hp : ∀ j∈s, -eps ≤ φ j) (ht : ∀ j∈s, -1 ≤ t j ∧ t j ≤ 1)
    (hs : ∑ j∈s, c j = 1) :
    ∑ j∈s, c j * φ j * t j ≤ (∑ j∈s, c j * φ j) + 2*eps := by
  have h : ∀ j ∈ s, c j * φ j * t j ≤ c j * φ j + c j*(2*eps) := by
    intro j hj
    have a := mul_nonneg (show 0 ≤ φ j + eps by linarith [hp j hj])
                         (show 0 ≤ 1-t j by linarith [(ht j hj).2])
    have b := mul_nonneg he (show 0 ≤ 1+t j by linarith [(ht j hj).1])
    have k : φ j * t j ≤ φ j + 2*eps := by linarith
    nlinarith [mul_nonneg (hc j hj) (sub_nonneg.mpr k)]
  calc
    _ ≤ ∑ j∈s, (c j*φ j + c j*(2*eps)) := Finset.sum_le_sum h
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs,one_mul]

-- Lower-energy endpoint of every close pair involving a high-momentum
-- endpoint lies in the same *thermal* high-energy tail.
theorem forced_energy (Ei Ej gap floor : ℝ) (hij : Ei ≤ Ej) (hg : Ej-Ei ≤ gap)
    (hf : floor ≤ Ei ∨ floor ≤ Ej) : floor-gap ≤ Ei := by
  rcases hf with hi|hj <;> linarith

-- High initial columns and shifted high final rows are bounded separately.
theorem row_col_price (M P C a b : ℝ) (h1 : a ≤ M*P)
    (h2 : b ≤ C*(M*P)) : a+b ≤ (1+C)*(M*P) := by nlinarith

#print axioms phase_veto
#print axioms sign_mod2
#print axioms check_sum
#print axioms half_roster
#print axioms signed_screw_abs
#print axioms translate_dominates
#print axioms forced_energy
#print axioms row_col_price
end D06R127Transverse
