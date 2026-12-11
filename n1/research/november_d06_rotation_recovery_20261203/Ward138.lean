import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace D06Ward138
open scoped BigOperators

/-- The exact positive frame coefficient after allocating half of each incident edge. -/
theorem frame_weight (r : ℝ) (hr : r ≠ 0) :
    6 * (3/16 : ℝ) + 12/(4*r) = 9/8 + 3/r := by
  field_simp
  ring

/-- Orthogonality kills the constant part of a weighted strict matrix element. -/
theorem scalar_subtraction {n : ℕ} (q a : Fin n → ℝ) (c : ℝ) (h : ∑ i, a i = 0) :
    ∑ i, (q i-c)*a i = ∑ i, q i*a i := by
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

/-- Exact pairwise spread identity for arbitrary finite weighted virtual spectra. -/
theorem spread {n : ℕ} (p q : Fin n → ℝ) (h : ∑ i, p i = 1) :
    (∑ i, ∑ j, p i*p j*(q i-q j)^2) =
    2*((∑ i, p i*(q i)^2)-(∑ i, p i*q i)^2) := by
  have hi (i : Fin n) :
      (∑ j, p i * p j * (q i-q j)^2) =
      p i * (q i)^2 - (2*p i*q i)*(∑ j, p j*q j) + p i * (∑ j, p j*(q j)^2) := by
    calc
      _ = ∑ j, ((p i*(q i)^2)*p j - (2*p i*q i)*(p j*q j) + p i*(p j*(q j)^2)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                        ← Finset.mul_sum, ← Finset.mul_sum, h, mul_one]
  simp_rw [hi]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h, one_mul]
  have hm : (∑ i, 2*p i*q i) = 2*(∑ i, p i*q i) := by
    simp only [Finset.mul_sum, mul_assoc]
  rw [hm]
  ring

/-- Exact finite Clifford even-word count for six complex modes per site. -/
theorem clifford_degree (k : ℝ) : ((12-k)-k)/2-6 = -k := by ring

/-- Stable lower-side spectral inequality; holds pointwise only for 0≤q≤1. -/
theorem low_deficit (q : ℝ) (h0 : 0≤q) (h1 : q≤1) : (1-q)^2 ≤ 1-q := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- The opposite placement supplies one inverse relative moment; this buys the cube. -/
theorem inverse_tail_gain (q ε : ℝ) (hq : 0 < q) (hε : q ≤ ε) : q^2 ≤ ε^3/q := by
  apply (le_div_iff₀ hq).mpr
  calc q^2*q = q^3 := by ring
       _ ≤ ε^3 := pow_le_pow_left₀ (le_of_lt hq) hε 3

#print axioms inverse_tail_gain
#print axioms frame_weight
#print axioms scalar_subtraction
#print axioms spread
#print axioms clifford_degree
#print axioms low_deficit
end D06Ward138
